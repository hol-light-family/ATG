# plain_tracer.py: THE TRACER WITH CUTS FOR THE UNCHANGED KERNEL, made from
# holtrace_save_cut.ml (the tracer that is written for HOLTrace's install+hashtt).
#   python3 -I plain_tracer.py holtrace_save_cut.ml OUT
# holtrace_save_cut.ml finds a type, a term or a theorem in its three tables by a hash of the
# whole value; HOLTrace's hashtt patch keeps that hash in a field of every type, term and
# theorem of the kernel. This repository is traced with the kernel as it is (README.md says
# why), and without that field OCaml's generic hash sees the top of a value only: the tables
# degrade, most of all where terms differ in a large numeral deep inside. This script writes
# the same tracer with tables that are keyed by the NUMBERS of the parts instead:
#   a type by its name and the numbers of its arguments;
#   a term by its kind and the numbers of its two parts (a variable or constant by its name
#   and the number of its type);
#   a theorem by the numbers of its conclusion and of its hypotheses;
# and with a cache from the address of a type or term to its number, so that an object that
# was met before costs one probe. The address is a hint only: a hit is checked by identity,
# a stale entry is a miss. The functions that write the lines are the ones of
# holtrace_save_cut.ml, in the same order, so the segments are the same, byte for byte, as
# those that holtrace_save_cut.ml writes under HOLTrace's plain install (checked).
# The script is a list of exact replacements of text; it stops if holtrace_save_cut.ml does not
# have the text that it expects.
import sys
src, dst = sys.argv[1:3]
s = open(src).read()
def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (s.count(old), old[:70])
    s = s.replace(old, new)

rep('''Printf.printf("===== loading holtrace_save (variant with cuts)\\n");;''',
    '''Printf.printf("===== loading holtrace_save (variant with cuts, unchanged kernel)\\n");;''')
rep('''(* Needs OCaml >= 5.2 (Dynarray.set, Dynarray.reset, Weak).                  *)
(* ========================================================================= *)''',
    '''(* Needs OCaml >= 5.2 (Dynarray.set, Dynarray.reset, Weak).                  *)
(*                                                                           *)
(* THIS FILE IS THE VARIANT FOR THE UNCHANGED KERNEL (HOLTrace's plain       *)
(* install, without its hashtt patch). holtrace_save_cut.ml finds a type, a  *)
(* term or a theorem in its tables by a hash of the whole value, which the   *)
(* hashtt patch keeps in a field of the value; without that field the hash   *)
(* of OCaml's generic tables sees the top of a value only and the tables     *)
(* degrade. Here the tables are keyed by the NUMBERS of the parts instead:   *)
(* a type by its name and the numbers of its arguments, a term by its kind   *)
(* and the numbers of its two parts (or its name and the number of its       *)
(* type), a theorem by the numbers of its hypotheses and its conclusion. A   *)
(* small cache from the address of a type or term to its number saves the    *)
(* descent for an object that was met before; the address is only a hint,    *)
(* checked by identity. The lines written are those of                      *)
(* holtrace_save_cut.ml; the change (9) below and what follows from it are   *)
(* the only differences to that file.                                        *)
(* ========================================================================= *)''')

# ---- the tables
rep('''  let some_type = bool_ty
  let id2type = Dynarray.make 0 some_type
  let type2id = Hashtbl.create 16384

  let some_constant = mk_const("=",[])
  let id2term = Dynarray.make 0 some_constant
  let term2id = Hashtbl.create 16384

  let some_thm = orig_REFL some_constant
  let id2thm = Dynarray.make 0 some_thm
  let thm2id = Hashtbl.create 16384
''',
'''  (* (9) the tables are keyed by the numbers of the parts:                   *)
  (* a type variable (name,[-1]); a type (name,numbers of the arguments);    *)
  (* a variable (0,type,0,name); a constant (1,type,0,name); a combination   *)
  (* (2,function,argument,""); an abstraction (3,variable,body,""); a        *)
  (* theorem: the number of its conclusion, then those of its hypotheses    *)
  let some_type = bool_ty
  let id2type = Dynarray.make 0 some_type
  let type2id = (Hashtbl.create 16384 : (string * int list,int) Hashtbl.t)

  let some_constant = mk_const("=",[])
  let id2term = Dynarray.make 0 some_constant
  let term2id =
    (Hashtbl.create 16384 : (int * int * int * string,int) Hashtbl.t)

  let some_thm = orig_REFL some_constant
  let id2thm = Dynarray.make 0 some_thm
  let thm2id = (Hashtbl.create 16384 : (int list,int) Hashtbl.t)

  (* the cache: a type or term that was met before, at a place computed from *)
  (* its address, and its number; a hit is an identical object               *)
  let hint_size = 1 lsl 20
  let hint_index (x:'a) : int = ((Obj.magic x : int) lsr 3) land (hint_size - 1)
  let ty_hint_obj = Array.make hint_size some_type
  let ty_hint_id = Array.make hint_size (-1)
  let tm_hint_obj = Array.make hint_size some_constant
  let tm_hint_id = Array.make hint_size (-1)
  let reset_hints() =
    Array.fill ty_hint_obj 0 hint_size some_type;
    Array.fill ty_hint_id 0 hint_size (-1);
    Array.fill tm_hint_obj 0 hint_size some_constant;
    Array.fill tm_hint_id 0 hint_size (-1)

  (* the number of a type, term or theorem that the open segment has; these  *)
  (* write nothing and raise Not_found for what the segment does not have    *)
  let rec lookup_type ty =
    let h = hint_index ty in
    if Array.unsafe_get ty_hint_obj h == ty && Array.unsafe_get ty_hint_id h >= 0
    then Array.unsafe_get ty_hint_id h else begin
      let id =
        (match ty with
         | Tyvar name -> Hashtbl.find type2id (name,[-1])
         | Tyapp(name,args) -> Hashtbl.find type2id (name,map lookup_type args)) in
      Array.unsafe_set ty_hint_obj h ty; Array.unsafe_set ty_hint_id h id; id
    end

  let rec lookup_term tm =
    let h = hint_index tm in
    if Array.unsafe_get tm_hint_obj h == tm && Array.unsafe_get tm_hint_id h >= 0
    then Array.unsafe_get tm_hint_id h else begin
      let id =
        (match tm with
         | Var(s,ty) -> Hashtbl.find term2id (0,lookup_type ty,0,s)
         | Const(s,ty) -> Hashtbl.find term2id (1,lookup_type ty,0,s)
         | Comb(f,x) ->
           let fid = lookup_term f in
           Hashtbl.find term2id (2,fid,lookup_term x,"")
         | Abs(v,b) ->
           let vid = lookup_term v in
           Hashtbl.find term2id (3,vid,lookup_term b,"")) in
      Array.unsafe_set tm_hint_obj h tm; Array.unsafe_set tm_hint_id h id; id
    end

  (* the conclusion first: the generic hash of a key looks at its head *)
  let thm_key th = lookup_term (concl th) :: map lookup_term (hyp th)
  let lookup_thm th = Hashtbl.find thm2id (thm_key th)
''')

rep('''  let add_type ty =
    let id = Dynarray.length id2type in
    Dynarray.add_last id2type ty;
    Hashtbl.add type2id ty id;
    ty,id

  let add_term tm =
    let id = Dynarray.length id2term in
    Dynarray.add_last id2term tm;
    Hashtbl.add term2id tm id;
    tm,id
''',
'''  let add_type ty key =
    let id = Dynarray.length id2type in
    Dynarray.add_last id2type ty;
    Hashtbl.add type2id key id;
    let h = hint_index ty in
    Array.unsafe_set ty_hint_obj h ty; Array.unsafe_set ty_hint_id h id;
    ty,id

  let add_term tm key =
    let id = Dynarray.length id2term in
    Dynarray.add_last id2term tm;
    Hashtbl.add term2id key id;
    let h = hint_index tm in
    Array.unsafe_set tm_hint_obj h tm; Array.unsafe_set tm_hint_id h id;
    tm,id
''')

# ---- dedup_type, dedup_term
a = s.index('''  let rec dedup_type ty =
    try let id = Hashtbl.find type2id ty in Dynarray.get id2type id,id''')
b = s.index('''  (* a constant met for the first time in the open segment: its definition  *)''')
new_dedup = '''  let rec dedup_type ty =
    try let id = lookup_type ty in Dynarray.get id2type id,id
    with Not_found -> begin
      match ty with
      | Tyvar name ->
        trace 'a' [] name; add_type ty (name,[-1])
      | Tyapp(name,args) ->
        if not (Hashtbl.mem declared_tys name) then begin
          declare_type name; dedup_type ty
        end else begin
          let ids = map (fun a -> snd(dedup_type a)) args in
          (* a definition written on the way may have brought the type in *)
          match Hashtbl.find_opt type2id (name,ids) with
          | Some id -> Dynarray.get id2type id,id
          | None ->
            trace 'b' ((length ids)::(map typeid2compress ids)) name;
            add_type ty (name,ids)
        end
    end

  (* the term with this key, or the new term: its line by write *)
  and find_or_add_term tm key write =
    match Hashtbl.find_opt term2id key with
    | Some id -> Dynarray.get id2term id,id
    | None -> write (); add_term tm key

  and dedup_term tm =
    try let id = lookup_term tm in Dynarray.get id2term id,id
    with Not_found -> begin
      match tm with
      | Const(s,ty) ->
        if not (Hashtbl.mem declared_consts s) then begin
          declare_const s; dedup_term tm
        end else begin
          let _,tyid = dedup_type ty in
          find_or_add_term tm (1,tyid,0,s)
            (fun () -> trace 'c' [typeid2compress tyid] s)
        end
      | Var(s,ty) ->
        let _,tyid = dedup_type ty in
        find_or_add_term tm (0,tyid,0,s)
          (fun () -> trace 'd' [typeid2compress tyid] s)
      | Comb(f,x) ->
        let _,fid = dedup_term f in
        let _,xid = dedup_term x in
        let _,tyid = dedup_type(type_of tm) in
        find_or_add_term tm (2,fid,xid,"")
          (fun () ->
             trace 'e' [typeid2compress tyid;termid2compress fid;termid2compress xid] "")
      | Abs(v,b) ->
        let _,vid = dedup_term v in
        let _,bid = dedup_term b in
        let _,tyid = dedup_type(type_of tm) in
        find_or_add_term tm (3,vid,bid,"")
          (fun () ->
             trace 'f' [typeid2compress tyid;termid2compress vid;termid2compress bid] "")
    end

'''
s = s[:a] + new_dedup + s[b:]

# ---- thm_line
rep('''    let id = Dynarray.length id2thm in
    Dynarray.add_last id2thm th;
    Hashtbl.add thm2id th id;
    id
''',
'''    let id = Dynarray.length id2thm in
    Dynarray.add_last id2thm th;
    Hashtbl.add thm2id (thm_key th) id;
    id
''')

# ---- dedup_thm
rep('''  and dedup_thm th =
    try let id = Hashtbl.find thm2id th in Dynarray.get id2thm id,id
    with Not_found -> begin
      between();
      if hyp th = [] then begin
        let _,cid = dedup_term (concl th) in
        if Hashtbl.mem thm2id th then dedup_thm th else begin''',
'''  and dedup_thm th =
    try let id = lookup_thm th in Dynarray.get id2thm id,id
    with Not_found -> begin
      between();
      if hyp th = [] then begin
        let _,cid = dedup_term (concl th) in
        if Hashtbl.mem thm2id [cid] then dedup_thm th else begin''')

rep('''  let type2compress ty = typeid2compress (Hashtbl.find type2id ty)
  let term2compress tm = termid2compress (Hashtbl.find term2id tm)
''',
'''  let type2compress ty = typeid2compress (lookup_type ty)
  let term2compress tm = termid2compress (lookup_term tm)
''')

rep('''  let known result =
    try Some (Dynarray.get id2thm (Hashtbl.find thm2id result))
    with Not_found -> None
''',
'''  let known result =
    try Some (Dynarray.get id2thm (lookup_thm result))
    with Not_found -> None
''')

rep('''    let id = Hashtbl.find thm2id uth in
    Dynarray.set id2thm id th;
    Hashtbl.replace thm2id th id;
    Hashtbl.replace noname id ();''',
'''    let id = lookup_thm uth in
    Dynarray.set id2thm id th;
    Hashtbl.replace noname id ();''')

rep('''    Dynarray.reset id2type; Hashtbl.reset type2id;
    Dynarray.reset id2term; Hashtbl.reset term2id;
    Dynarray.reset id2thm; Hashtbl.reset thm2id;''',
'''    Dynarray.reset id2type; Hashtbl.reset type2id;
    Dynarray.reset id2term; Hashtbl.reset term2id;
    Dynarray.reset id2thm; Hashtbl.reset thm2id;
    reset_hints();''')

rep('''    List.iter (fun (i,th) -> Hashtbl.replace thm2id th i) !alive;
    !alive''',
'''    List.iter (fun (i,th) -> Hashtbl.replace thm2id (thm_key th) i) !alive;
    !alive''')

rep('''        else (incr nhyp; Hashtbl.find thm2id (disch_all th)) in''',
    '''        else (incr nhyp; lookup_thm (disch_all th)) in''')

rep('''Printf.printf("===== finished loading holtrace_save (variant with cuts)\\n");;''',
    '''Printf.printf("===== finished loading holtrace_save (cuts, unchanged kernel)\\n");;''')
assert 'Hashtbl.find type2id ty' not in s and 'Hashtbl.find term2id tm' not in s
assert 'term_is_new' not in s, 'term_is_new left'
open(dst, 'w').write(s)
print('plain_tracer.py: the tracer for the unchanged kernel is written to %s' % dst)
