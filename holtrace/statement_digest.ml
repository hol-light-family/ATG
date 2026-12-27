(* ========================================================================= *)
(* statement_digest.ml: digests of statements and of the definitions under   *)
(* them, for the comparison of the theorems of the traced session with the   *)
(* theorems that the replay restores and with what the link check reads in   *)
(* the last segment. The file is read by both sessions behind hol.ml, before *)
(* anything else, so its functions are the same closures over HOL Light's    *)
(* core in both. It uses the destructors of the kernel only (no pattern on a *)
(* constructor), so it gives the same values in a tracing copy of HOL Light  *)
(* whose kernel carries hashes (HT_HASHTT=1) as in one whose kernel does not.*)
(*                                                                           *)
(*   ht_digest th        MD5 of the statement written out with every name    *)
(*                       and type (hypotheses and conclusion): the quick     *)
(*                       comparison of ALL named theorems in a trial.        *)
(*   ht_sha_term tm      the structural SHA-256 of a term, THE SAME FUNCTION *)
(*                       as in seglink.py (its d_tyvar .. d_abs): names and  *)
(*                       types at the leaves, bound variables by name; the   *)
(*                       names that HOL Light generates (?n, _n) numbered in *)
(*                       the order in which the term has them.               *)
(*   ht_deep tm          the digest of a statement WITH ITS DEFINITIONS: the *)
(*                       SHA-256 of the lines                                *)
(*                         S <digest of the statement>                       *)
(*                         C <constant> <digest of the term c = t of its     *)
(*                            definition, c a variable>                      *)
(*                         T <type> <abs> <rep> <type variables> <digest of  *)
(*                            the representing type> <digest of the          *)
(*                            predicate> (generated names numbered over the  *)
(*                            three together)                                *)
(*                         U <constant without a definition>                 *)
(*                         V <type without a definition>                     *)
(*                       for every constant and type that the statement      *)
(*                       uses, and that the definitions of those use, and so *)
(*                       on down to the primitives (=, @; bool, fun, ind);   *)
(*                       the lines behind S in the order of their bytes. The *)
(*                       definitions are the session's: definitions() of the *)
(*                       kernel and the list of type definitions that        *)
(*                       HOLTrace keeps (holtrace_typedef_thms).             *)
(*   ht_statement_line   one line of the file of the headline theorems.      *)
(*   ht_proc_kb          the peak memory of the process, for the logs.       *)
(* ========================================================================= *)

let ht_digest : thm -> string =
  let is_vartype = is_vartype and dest_vartype = dest_vartype
  and dest_type = dest_type and is_var = is_var and dest_var = dest_var
  and is_const = is_const and dest_const = dest_const and is_comb = is_comb
  and dest_comb = dest_comb and dest_abs = dest_abs and hyp = hyp
  and concl = concl in
  let canon (tm:term) : string =
    let b = Stdlib.Buffer.create 4096 in
    let add_c = Stdlib.Buffer.add_char b
    and add_s = Stdlib.Buffer.add_string b in
    let rec ty t =
      if is_vartype t then (add_c '\''; add_s (dest_vartype t); add_c ' ')
      else begin
        let s,args = dest_type t in
        add_c '['; add_s s; add_c ' '; Stdlib.List.iter ty args; add_c ']'
      end in
    let rec go t =
      if is_var t then
        (let s,t' = dest_var t in add_c 'v'; add_s s; add_c ':'; ty t')
      else if is_const t then
        (let s,t' = dest_const t in add_c 'c'; add_s s; add_c ':'; ty t')
      else if is_comb t then
        (let f,x = dest_comb t in add_c '('; go f; go x; add_c ')')
      else
        (let v,bod = dest_abs t in add_c '\\'; go v; go bod) in
    go tm; Stdlib.Buffer.contents b in
  fun th ->
    Stdlib.Digest.to_hex (Stdlib.Digest.string
      (Stdlib.String.concat "|" (Stdlib.List.map canon (hyp th)) ^
       "|-" ^ canon (concl th)));;

(* ------------------------------------------------------------------------- *)
(* A number of kB from /proc/self/status (Linux; elsewhere 0): ht_proc_kb    *)
(* "VmHWM:" is the peak resident size of the process, "VmRSS:" the present   *)
(* one. The two sessions print them for the tables of the results.           *)
(* ------------------------------------------------------------------------- *)

let ht_proc_kb (field:string) : int =
  try
    let ic = Stdlib.open_in "/proc/self/status" in
    let r = ref 0 and n = Stdlib.String.length field in
    (try
       while !r = 0 do
         let l = Stdlib.input_line ic in
         if Stdlib.String.length l > n && Stdlib.String.sub l 0 n = field then
           r := Stdlib.Scanf.sscanf
                  (Stdlib.String.sub l n (Stdlib.String.length l - n))
                  " %d" (fun x -> x)
       done
     with End_of_file -> ());
    Stdlib.close_in ic; !r
  with _ -> 0;;

(* ------------------------------------------------------------------------- *)
(* SHA-256 (FIPS 180-4) of a string, as 32 bytes. OCaml's standard library   *)
(* has no SHA-256; this one is checked against sha256sum by the run script.  *)
(* ------------------------------------------------------------------------- *)

let ht_sha256 : string -> string =
  let k = [|
    0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5; 0x3956c25b; 0x59f111f1;
    0x923f82a4; 0xab1c5ed5; 0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3;
    0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174; 0xe49b69c1; 0xefbe4786;
    0x0fc19dc6; 0x240ca1cc; 0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
    0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7; 0xc6e00bf3; 0xd5a79147;
    0x06ca6351; 0x14292967; 0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13;
    0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85; 0xa2bfe8a1; 0xa81a664b;
    0xc24b8b70; 0xc76c51a3; 0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
    0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5; 0x391c0cb3; 0x4ed8aa4a;
    0x5b9cca4f; 0x682e6ff3; 0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208;
    0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2 |] in
  let m = 0xffffffff in
  let rotr x n = ((x lsr n) lor (x lsl (32 - n))) land m in
  let w = Stdlib.Array.make 64 0 in
  fun msg ->
    let len = Stdlib.String.length msg in
    let total = ((len + 8) / 64 + 1) * 64 in
    let b = Stdlib.Bytes.make total '\000' in
    Stdlib.Bytes.blit_string msg 0 b 0 len;
    Stdlib.Bytes.set b len '\128';
    for i = 0 to 7 do
      Stdlib.Bytes.set b (total - 1 - i)
        (Stdlib.Char.chr (((8 * len) lsr (8 * i)) land 255))
    done;
    let h0 = ref 0x6a09e667 and h1 = ref 0xbb67ae85 and h2 = ref 0x3c6ef372
    and h3 = ref 0xa54ff53a and h4 = ref 0x510e527f and h5 = ref 0x9b05688c
    and h6 = ref 0x1f83d9ab and h7 = ref 0x5be0cd19 in
    for blk = 0 to total / 64 - 1 do
      for t = 0 to 15 do
        let p = 64 * blk + 4 * t in
        let byte i = Stdlib.Char.code (Stdlib.Bytes.get b (p + i)) in
        w.(t) <- (byte 0 lsl 24) lor (byte 1 lsl 16) lor (byte 2 lsl 8)
                 lor byte 3
      done;
      for t = 16 to 63 do
        let x = w.(t - 15) and y = w.(t - 2) in
        let s0 = (rotr x 7) lxor (rotr x 18) lxor (x lsr 3)
        and s1 = (rotr y 17) lxor (rotr y 19) lxor (y lsr 10) in
        w.(t) <- (w.(t - 16) + s0 + w.(t - 7) + s1) land m
      done;
      let a = ref !h0 and bb = ref !h1 and c = ref !h2 and d = ref !h3
      and e = ref !h4 and f = ref !h5 and g = ref !h6 and h = ref !h7 in
      for t = 0 to 63 do
        let s1 = (rotr !e 6) lxor (rotr !e 11) lxor (rotr !e 25) in
        let ch = (!e land !f) lxor ((lnot !e) land m land !g) in
        let t1 = (!h + s1 + ch + k.(t) + w.(t)) land m in
        let s0 = (rotr !a 2) lxor (rotr !a 13) lxor (rotr !a 22) in
        let mj = (!a land !bb) lxor (!a land !c) lxor (!bb land !c) in
        let t2 = (s0 + mj) land m in
        h := !g; g := !f; f := !e; e := (!d + t1) land m;
        d := !c; c := !bb; bb := !a; a := (t1 + t2) land m
      done;
      h0 := (!h0 + !a) land m; h1 := (!h1 + !bb) land m;
      h2 := (!h2 + !c) land m; h3 := (!h3 + !d) land m;
      h4 := (!h4 + !e) land m; h5 := (!h5 + !f) land m;
      h6 := (!h6 + !g) land m; h7 := (!h7 + !h) land m
    done;
    let out = Stdlib.Bytes.create 32 in
    Stdlib.List.iteri (fun i x ->
        for j = 0 to 3 do
          Stdlib.Bytes.set out (4 * i + j)
            (Stdlib.Char.chr ((x lsr (8 * (3 - j))) land 255))
        done)
      [!h0; !h1; !h2; !h3; !h4; !h5; !h6; !h7];
    Stdlib.Bytes.to_string out;;

let ht_hex (s:string) : string =
  let b = Stdlib.Buffer.create (2 * Stdlib.String.length s) in
  Stdlib.String.iter (fun c ->
      Stdlib.Buffer.add_string b
        (Stdlib.Printf.sprintf "%02x" (Stdlib.Char.code c))) s;
  Stdlib.Buffer.contents b;;

(* ------------------------------------------------------------------------- *)
(* The structural digest of a type and of a term (32 bytes), as seglink.py   *)
(* computes it from the lines of a segment:                                  *)
(*   type variable   H("a" name)          type   H("b" name 0 args..)        *)
(*   constant        H("c" name 0 type)   variable   H("d" name 0 type)      *)
(*   application     H("e" f x)           abstraction   H("f" v body)        *)
(* (0 is the byte 0; args, type, f, x, v, body are digests).                 *)
(*                                                                           *)
(* NAMES THAT HOL LIGHT GENERATES ARE NUMBERED FIRST. The parser invents a   *)
(* type variable ?n where a quotation leaves a type open, and genvar makes   *)
(* variables _n; n counts what the session has done before, so one and the   *)
(* same definition has another n in a session with another history (the      *)
(* library of HOL Light has such definitions: ITER, ring_pow, permutes ..).  *)
(* In the term that is digested (a statement, or one definition) a type      *)
(* variable whose name is ? and digits becomes ?1, ?2, .. and a variable     *)
(* whose name is _ and digits becomes _1, _2, .., in the order in which the  *)
(* names are first met when the term is walked from the left: an application *)
(* as its function, then its argument; an abstraction as its variable, then  *)
(* its body; a variable or constant as its name, then its type; a type as    *)
(* its arguments from the left. ALL names of these two forms are renamed and *)
(* no others, so the renaming is one to one, and a term without such names   *)
(* has the digest of its structure as it is.                                 *)
(* A context (ht_names ()) holds the numbers given so far and the digests of *)
(* the types met under them.                                                 *)
(* ------------------------------------------------------------------------- *)

let ht_generated (c:char) (s:string) : bool =
  let n = Stdlib.String.length s in
  n > 1 && Stdlib.String.get s 0 = c &&
  (let rec digits i =
     i >= n ||
     (let d = Stdlib.String.get s i in
      d >= '0' && d <= '9' && digits (i + 1)) in
   digits 1);;

let ht_names () :
    (string,string) Stdlib.Hashtbl.t * (string,string) Stdlib.Hashtbl.t *
    (hol_type,string) Stdlib.Hashtbl.t =
  Stdlib.Hashtbl.create 16,Stdlib.Hashtbl.create 16,Stdlib.Hashtbl.create 256;;

let ht_rename (c:char) (tbl:(string,string) Stdlib.Hashtbl.t) (s:string)
    : string =
  if not (ht_generated c s) then s else
  match Stdlib.Hashtbl.find_opt tbl s with
  | Some t -> t
  | None ->
    let t = Stdlib.String.make 1 c ^
            Stdlib.string_of_int (Stdlib.Hashtbl.length tbl + 1) in
    Stdlib.Hashtbl.replace tbl s t; t;;

let ht_sha_type_in :
    (string,string) Stdlib.Hashtbl.t * (string,string) Stdlib.Hashtbl.t *
    (hol_type,string) Stdlib.Hashtbl.t -> hol_type -> string =
  let is_vartype = is_vartype and dest_vartype = dest_vartype
  and dest_type = dest_type in
  fun (tyv,_,memo) ->
    let rec go ty =
      match Stdlib.Hashtbl.find_opt memo ty with
      | Some d -> d
      | None ->
        let d =
          if is_vartype ty then
            ht_sha256 ("a" ^ ht_rename '?' tyv (dest_vartype ty))
          else begin
            let s,args = dest_type ty in
            let ds =                         (* the arguments from the left *)
              Stdlib.List.fold_left (fun acc a -> go a :: acc) [] args in
            ht_sha256 ("b" ^ s ^ "\000" ^
                       Stdlib.String.concat "" (Stdlib.List.rev ds))
          end in
        Stdlib.Hashtbl.replace memo ty d; d in
    go;;

let ht_sha_term_in :
    (string,string) Stdlib.Hashtbl.t * (string,string) Stdlib.Hashtbl.t *
    (hol_type,string) Stdlib.Hashtbl.t -> term -> string =
  let is_var = is_var and dest_var = dest_var and is_const = is_const
  and dest_const = dest_const and is_comb = is_comb and dest_comb = dest_comb
  and dest_abs = dest_abs in
  let memo : (string,string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
  let leaf key =
    match Stdlib.Hashtbl.find_opt memo key with
    | Some d -> d
    | None -> (let d = ht_sha256 key in Stdlib.Hashtbl.replace memo key d; d) in
  fun ctx ->
    let _,var,_ = ctx in
    let ty = ht_sha_type_in ctx in
    let rec go t =
      if is_var t then
        (let s,y = dest_var t in
         let s' = ht_rename '_' var s in     (* the name, then the type *)
         let dy = ty y in leaf ("d" ^ s' ^ "\000" ^ dy))
      else if is_const t then
        (let s,y = dest_const t in
         let dy = ty y in leaf ("c" ^ s ^ "\000" ^ dy))
      else if is_comb t then
        (let f,x = dest_comb t in
         let df = go f in let dx = go x in ht_sha256 ("e" ^ df ^ dx))
      else
        (let v,bod = dest_abs t in
         let dv = go v in let db = go bod in ht_sha256 ("f" ^ dv ^ db)) in
    go;;

(* the digest of a statement by itself *)
let ht_sha_term (tm:term) : string = ht_sha_term_in (ht_names ()) tm;;

(* ------------------------------------------------------------------------- *)
(* The definitions of the session, read when the function is called:         *)
(* constant -> (its type, the right side of its definition); type -> (abs,   *)
(* rep, type variables, representing type, predicate); abs or rep -> type.   *)
(* A type definition is read off its second theorem,                         *)
(*   |- P r = (rep (abs r) = r).                                             *)
(* The fourth table keeps the lines C and T that ht_deep has made.           *)
(* ------------------------------------------------------------------------- *)

let ht_session_defs :
    unit -> (string,hol_type * term) Stdlib.Hashtbl.t *
            (string,string * string * string list * hol_type * term)
              Stdlib.Hashtbl.t *
            (string,string) Stdlib.Hashtbl.t *
            (string,string) Stdlib.Hashtbl.t =
  let dest_eq = dest_eq and concl = concl and dest_const = dest_const
  and is_var = is_var and dest_comb = dest_comb and type_of = type_of
  and dest_type = dest_type and dest_vartype = dest_vartype
  and definitions = definitions
  and holtrace_typedef_thms = holtrace_typedef_thms in
  fun () ->
    let consts = Stdlib.Hashtbl.create 8192
    and types = Stdlib.Hashtbl.create 256
    and absrep = Stdlib.Hashtbl.create 512 in
    Stdlib.List.iter (fun th ->
        let c,r = dest_eq (concl th) in
        let s,ty = dest_const c in
        Stdlib.Hashtbl.replace consts s (ty,r))
      (definitions ());
    Stdlib.List.iter (fun th ->
        let l,r = dest_eq (concl th) in
        if not (is_var r) then begin
          let p,rv = dest_comb l in
          let ra,_ = dest_eq r in
          let rep,ar = dest_comb ra in
          let abs,_ = dest_comb ar in
          let tyname,tyvars = dest_type (type_of ar) in
          let absname = fst (dest_const abs)
          and repname = fst (dest_const rep) in
          Stdlib.Hashtbl.replace types tyname
            (absname,repname,Stdlib.List.map dest_vartype tyvars,
             type_of rv,p);
          Stdlib.Hashtbl.replace absrep absname tyname;
          Stdlib.Hashtbl.replace absrep repname tyname
        end)
      (holtrace_typedef_thms ());
    consts,types,absrep,(Stdlib.Hashtbl.create 1024);;

(* ------------------------------------------------------------------------- *)
(* The digest of a statement with its definitions: (digest of the statement  *)
(* in hex, deep digest in hex, number of constants with a definition, number *)
(* of types with a definition, the names without a definition).              *)
(* ------------------------------------------------------------------------- *)

let ht_deep :
    (string,hol_type * term) Stdlib.Hashtbl.t *
    (string,string * string * string list * hol_type * term)
      Stdlib.Hashtbl.t *
    (string,string) Stdlib.Hashtbl.t * (string,string) Stdlib.Hashtbl.t ->
    term -> string * string * int * int * string list =
  let is_vartype = is_vartype and dest_type = dest_type and is_var = is_var
  and dest_var = dest_var and is_const = is_const and dest_const = dest_const
  and is_comb = is_comb and dest_comb = dest_comb and dest_abs = dest_abs
  and mk_var = mk_var and mk_eq = mk_eq in
  fun (consts,types,absrep,made) tm ->
    let line key f =
      match Stdlib.Hashtbl.find_opt made key with
      | Some l -> l
      | None -> (let l = f () in Stdlib.Hashtbl.replace made key l; l) in
    let seen_c = Stdlib.Hashtbl.create 1024
    and seen_t = Stdlib.Hashtbl.create 128
    and seen_ty : (hol_type,unit) Stdlib.Hashtbl.t =
      Stdlib.Hashtbl.create 1024 in
    let lines = ref [] and nc = ref 0 and nt = ref 0 and undef = ref [] in
    let rec do_type ty =
      if not (Stdlib.Hashtbl.mem seen_ty ty) then begin
        Stdlib.Hashtbl.replace seen_ty ty ();
        if not (is_vartype ty) then begin
          let s,args = dest_type ty in
          tycon s; Stdlib.List.iter do_type args
        end
      end
    and tycon s =
      if not (Stdlib.Hashtbl.mem seen_t s) then begin
        Stdlib.Hashtbl.replace seen_t s ();
        match Stdlib.Hashtbl.find_opt types s with
        | Some (absname,repname,tyvars,rty,p) ->
          incr nt;
          lines := line ("T " ^ s) (fun () ->
              (* one context: the type variables as listed, the representing
                 type, the predicate *)
              let ctx = ht_names () in
              let tyv,_,_ = ctx in
              let vs =
                Stdlib.List.fold_left
                  (fun acc v -> ht_rename '?' tyv v :: acc) [] tyvars in
              let drty = ht_sha_type_in ctx rty in
              let dp = ht_sha_term_in ctx p in
              "T " ^ s ^ " " ^ absname ^ " " ^ repname ^ " " ^
              Stdlib.String.concat "," (Stdlib.List.rev vs) ^ " " ^
              ht_hex drty ^ " " ^ ht_hex dp) :: !lines;
          do_term p; do_type rty
        | None ->
          if not (Stdlib.List.mem s ["bool"; "fun"; "ind"]) then begin
            undef := s :: !undef; lines := ("V " ^ s) :: !lines
          end
      end
    and const s =
      if not (Stdlib.Hashtbl.mem seen_c s) then begin
        Stdlib.Hashtbl.replace seen_c s ();
        match Stdlib.Hashtbl.find_opt consts s with
        | Some (ty,r) ->
          incr nc;
          lines := line ("C " ^ s) (fun () ->
              "C " ^ s ^ " " ^
              ht_hex (ht_sha_term (mk_eq (mk_var (s,ty),r)))) :: !lines;
          do_type ty; do_term r
        | None ->
          (match Stdlib.Hashtbl.find_opt absrep s with
           | Some tyname -> tycon tyname
           | None ->
             if s <> "=" && s <> "@" then begin
               undef := s :: !undef; lines := ("U " ^ s) :: !lines
             end)
      end
    and do_term t =
      if is_var t then do_type (snd (dest_var t))
      else if is_const t then
        (let s,ty = dest_const t in const s; do_type ty)
      else if is_comb t then
        (let f,x = dest_comb t in do_term f; do_term x)
      else (let v,bod = dest_abs t in do_term v; do_term bod) in
    do_term tm;
    let d = ht_hex (ht_sha_term tm) in
    let text =
      Stdlib.String.concat ""
        (Stdlib.List.map (fun l -> l ^ "\n")
           (("S " ^ d) :: Stdlib.List.sort Stdlib.compare !lines)) in
    d,ht_hex (ht_sha256 text),!nc,!nt,
    Stdlib.List.sort Stdlib.compare !undef;;

(* ------------------------------------------------------------------------- *)
(* One line of the file of the headline theorems: name, number of            *)
(* hypotheses, digest of the conclusion, deep digest of the conclusion,      *)
(* constants and types with a definition under it, names without one (or -). *)
(* The traced session, the replay and the link check each write this file;   *)
(* the three files must be the same, byte for byte.                          *)
(* ------------------------------------------------------------------------- *)

let ht_statement_line =
  let hyp = hyp and concl = concl in
  fun defs (name:string) (th:thm) ->
    let d,deep,nc,nt,undef = ht_deep defs (concl th) in
    Stdlib.Printf.sprintf "%s\t%d\t%s\t%s\t%d\t%d\t%s" name
      (Stdlib.List.length (hyp th)) d deep nc nt
      (if undef = [] then "-" else Stdlib.String.concat "," undef);;

(* the line of a headline theorem in the log of a session *)
let ht_print_headline (l:string) : unit =
  match Stdlib.String.split_on_char '\t' l with
  | [n; h; d; deep; nc; nt; u] ->
    Stdlib.Printf.printf "@@HEADLINE %s hypotheses=%s sha256=%s deep=%s" n h d
      deep;
    Stdlib.Printf.printf " constants=%s types=%s undefined=%s@@\n%!" nc nt u
  | _ -> ();;
