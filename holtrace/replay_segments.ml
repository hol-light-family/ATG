(* ========================================================================= *)
(* replay_segments.ml: the replay of the segments of one traced session      *)
(* through the kernel of HOL Light, in ONE fresh session of the replay copy  *)
(* (HOLTrace's plain install: the kernel files are unchanged, and the        *)
(* restore function is HOLTrace's holtrace_restore.ml, unchanged). The file  *)
(* is read from the file that -init names, behind hol.ml and                 *)
(* statement_digest.ml, in an empty working directory: the replay reads no   *)
(* file of the proofs.                                                       *)
(*                                                                           *)
(* Before the first restore the statements of HT_CORE_STATEMENTS are parsed, *)
(* in the plain core of HOL Light: these are the headline statements whose   *)
(* constants are all the core's own (the file core_statements.txt).          *)
(* Then every segment is restored in order by holtrace_restore_worker: NEW   *)
(* AXIOMS ARE FORBIDDEN; new definitions are allowed (the first segment that *)
(* defines a constant or a type creates it; a definition of something that   *)
(* the session has, from HOL Light's core or from an earlier segment, is     *)
(* MATCHED with it by the kernel, or the restore fails); every theorem line  *)
(* is compared with the theorem that the kernel made. An axiom line that is  *)
(* not an axiom of the session is answered by holtrace_link_hook with a      *)
(* theorem that an EARLIER segment names HTL_n and that has exactly the      *)
(* statement of the line; otherwise the restore fails (no axiom is made).    *)
(* After each segment the theorems that it names HTL_n are put into the      *)
(* table that the hook reads (the names are read off the segment's lines).   *)
(* At the end, for every name of HT_HEADLINES: the theorem that the last     *)
(* segment gives that name is printed, and a line with the digest of its     *)
(* statement and of the definitions under it, as THIS session's kernel holds *)
(* them, is written to HT_STATEMENTS_OUT (statement_digest.ml). The lines    *)
(* are compared with those that the traced session wrote for its own         *)
(* theorems (HT_STATEMENTS, if it is given), and a statement of              *)
(* HT_CORE_STATEMENTS with the term parsed at the start. Then the axioms of  *)
(* the session are printed.                                                  *)
(*                                                                           *)
(* Environment: HT_MANIFEST (the manifest of the tracer: lines SEG k file    *)
(* ..) or HT_TRACES (the files in order, blanks between); HT_FOLLOW=1: the   *)
(* manifest is read as the tracer writes it (the replay runs beside the      *)
(* tracing session and waits for the next closed segment; it gives up when   *)
(* the file HT_STOP exists and the manifest has no line that ends in         *)
(* "last"); HT_HEADLINES, HT_STATEMENTS, HT_STATEMENTS_OUT,                  *)
(* HT_CORE_STATEMENTS: above; HT_THMS: the list that the tracing session     *)
(* wrote of the theorems that it named in the last segment (name, MD5 of the *)
(* statement, number of hypotheses): with HT_CHECK_THMS=1 (a trial) every    *)
(* listed theorem must have been restored from the last segment with that    *)
(* statement; HT_LINKS: a file that gets a line "k j name" per answered      *)
(* axiom line (segment k, answered by the theorem name of segment j).        *)
(* Lines of the log: @@CORE-EXPECTED, @@REPLAY-START, @@RESTORED,            *)
(* @@COMPACTED, @@LINK-FAILED, @@REPLAY-REFUSED, @@FOLLOW-GAVE-UP, @@NAMES,  *)
(* @@NAMES-CHECK, @@NAME-MISSING, @@NAME-DIFFERENT, @@HEADLINE, @@THM,       *)
(* @@OVER-CORE (a headline statement that uses constants and types of the    *)
(* core alone), @@HEADLINE-MISSING, @@HEADLINE-DIFFERENT, @@CORE-STATEMENT,  *)
(* @@HEADLINES, @@AXIOM, @@REPLAY-DONE.                                      *)
(* ========================================================================= *)

Sys.set_signal Sys.sigint Sys.Signal_ignore;;

(* a printed term or theorem on one line *)
let ht_one_line (s:string) : string =
  String.concat " " (List.filter (fun w -> w <> "")
    (String.split_on_char ' '
       (String.map (fun c -> if c = '\n' then ' ' else c) s)));;

let ht_words (s:string) : string list =
  List.filter (fun n -> n <> "")
    (String.split_on_char ' '
       (String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s));;

let ht_lines (file:string) : string list =
  let ic = Stdlib.open_in file in
  let rec go acc =
    match (try Some (Stdlib.input_line ic) with End_of_file -> None) with
    | Some l -> go (l :: acc)
    | None -> (Stdlib.close_in ic; List.rev acc) in
  go [];;

(* The statements over the core alone, parsed before any trace is read. In   *)
(* the file a line that begins in its first column is a name, and the lines  *)
(* behind it that begin with a blank are the statement (# begins a comment). *)
let ht_core_expected : (string * term) list =
  match Sys.getenv_opt "HT_CORE_STATEMENTS" with
  | Some f when Sys.file_exists f ->
    let recs =
      List.fold_left (fun acc l ->
          if String.length l = 0 || l.[0] = '#' then acc
          else if l.[0] = ' ' || l.[0] = '\t' then
            (match acc with
             | (n,s) :: rest -> (n,s ^ " " ^ String.trim l) :: rest
             | [] -> acc)
          else (String.trim l,"") :: acc)
        [] (ht_lines f) in
    List.rev_map (fun (n,s) ->
        let t = parse_term s in
        Printf.printf "@@CORE-EXPECTED %s %s@@\n%!" n
          (ht_one_line (string_of_term t));
        n,t)
      recs
  | _ -> [];;

(* The constants and the types of the core, before any trace is read; a term *)
(* is over the core when it uses no other.                                   *)
let ht_core_constants : string list = List.map fst (constants ());;
let ht_core_types : string list = List.map fst (types ());;
let ht_over_core (tm:term) : bool =
  let rec ty t =
    is_vartype t ||
    (let s,args = dest_type t in
     List.mem s ht_core_types && List.for_all ty args) in
  let rec go t =
    if is_var t then ty (snd (dest_var t))
    else if is_const t then
      (let s,t' = dest_const t in List.mem s ht_core_constants && ty t')
    else if is_comb t then (let f,x = dest_comb t in go f && go x)
    else (let v,b = dest_abs t in go v && go b) in
  go tm;;

let ht_rss_kb () : int =
  try
    let ic = Stdlib.open_in "/proc/self/status" in
    let r = ref 0 in
    (try
       while !r = 0 do
         let l = Stdlib.input_line ic in
         if String.length l > 6 && String.sub l 0 6 = "VmRSS:" then
           r := Scanf.sscanf l "VmRSS: %d" (fun x -> x)
       done
     with End_of_file -> ());
    Stdlib.close_in ic; !r
  with _ -> 0;;

(* the lines of the manifest so far: file, and whether it is the last one *)
let ht_manifest () : (string * bool) list =
  match Sys.getenv_opt "HT_MANIFEST" with
  | None -> []
  | Some m ->
    if not (Sys.file_exists m) then [] else
    let ic = Stdlib.open_in m in
    let rec go acc =
      match (try Some (Stdlib.input_line ic) with End_of_file -> None) with
      | Some l ->
        let ws = String.split_on_char ' ' l in
        (* a line counts when it is complete (it has its field redecl=) *)
        (match ws with
         | "SEG" :: _ :: f :: _
           when List.exists (fun w ->
                  String.length w > 7 && String.sub w 0 7 = "redecl=") ws ->
           go ((f,List.mem "last" ws) :: acc)
         | _ -> go acc)
      | None -> (Stdlib.close_in ic; List.rev acc) in
    go [];;

(* the segment files in order (without HT_FOLLOW: all known at the start) *)
let ht_segments : string list =
  match Sys.getenv_opt "HT_TRACES" with
  | Some s -> List.filter (fun s -> s <> "") (String.split_on_char ' ' s)
  | None -> List.map fst (ht_manifest ());;

(* a hash of a whole term (Hashtbl.hash looks at the first nodes only) *)
let rec ht_tyhash (ty:hol_type) : int =
  match ty with
  | Tyvar s -> Hashtbl.hash s
  | Tyapp(s,args) ->
    List.fold_left (fun a t -> (37 * a + ht_tyhash t + 1) land max_int)
      (Hashtbl.hash s) args;;

let rec ht_hash (tm:term) : int =
  match tm with
  | Var(s,ty) -> (2 * Hashtbl.hash s + 7 * ht_tyhash ty) land max_int
  | Const(s,ty) -> (2 * Hashtbl.hash s + 11 * ht_tyhash ty + 1) land max_int
  | Comb(f,x) -> (31 * ht_hash f + 17 * ht_hash x + 3) land max_int
  | Abs(v,b) -> (13 * ht_hash b + 19 * ht_hash v + 5) land max_int;;

(* the theorems HTL_n of the segments restored so far: hash of the          *)
(* statement -> theorem, segment, name, used by a later segment             *)
let ht_table : (int, thm * int * string * bool ref) Hashtbl.t =
  Hashtbl.create 100000;;
let ht_cur = ref 0;;
let ht_linked = ref 0;;
let ht_link_failed = ref 0;;
let ht_links_out =
  match Sys.getenv_opt "HT_LINKS" with
  | Some f -> Some (Stdlib.open_out f)
  | None -> None;;

(* The restore prints every matched definition, every answered axiom line    *)
(* and every named theorem, with types and without: while it runs, a term is *)
(* printed as <tm>.                                                          *)
let ht_quiet_printer =
  (fun fmt (_:term) -> Format.pp_print_string fmt "<tm>");;

(* a term in full, on one line of at most 300 characters *)
let ht_short (t:term) : string =
  let quiet =
    (try delete_user_printer "ht_quiet"; true with Failure _ -> false) in
  let s = ht_one_line (string_of_term t) in
  if quiet then install_user_printer ("ht_quiet",ht_quiet_printer);
  if String.length s > 300 then String.sub s 0 300 ^ " .." else s;;

(* the answer to an axiom line that is no axiom of the session *)
holtrace_link_hook := (fun t ->
  match List.find_opt (fun (th,_,_,_) -> hyp th = [] && concl th = t)
          (Hashtbl.find_all ht_table (ht_hash t)) with
  | Some (th,j,name,used) ->
    incr ht_linked; used := true;
    (match ht_links_out with
     | Some oc -> Printf.fprintf oc "%d %d %s\n" !ht_cur j name
     | None -> ());
    Some th
  | None ->
    incr ht_link_failed;
    Printf.printf
      "@@LINK-FAILED seg=%d no theorem HTL_n of an earlier segment states: %s@@\n%!"
      !ht_cur (ht_short t);
    None);;

(* The names HTL_n that a segment gives, read off its lines "/" (the number  *)
(* of the theorem, then the name). The tracer writes HTL_1, HTL_2, .. without *)
(* a gap; a pruned segment keeps some of them, so they are read, not counted. *)
let ht_htl_names (f:string) : string list =
  let ic = Stdlib.open_in_bin f in
  let acc = ref [] in
  let digit c = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'V') in
  (try
     while true do
       let l = Stdlib.input_line ic in
       let n = String.length l in
       if n > 5 && l.[0] = '/' then begin
         let i = ref 1 in
         if String.contains "!@#$%^&*()" l.[1] then i := 2
         else begin
           if l.[!i] = '-' then incr i;
           while !i < n && digit l.[!i] do incr i done;
           if !i < n && l.[!i] = ' ' then incr i
         end;
         if n - !i > 4 && String.sub l !i 4 = "HTL_" then
           acc := String.sub l !i (n - !i) :: !acc
       end
     done
   with End_of_file -> ());
  Stdlib.close_in ic;
  List.rev !acc;;

(* the theorems that the segment just restored names HTL_n *)
let ht_collect (k:int) (f:string) : int =
  let names = ht_htl_names f in
  List.iter (fun name ->
      let th =
        (try holtrace_restore_name2thm name
         with Not_found -> failwith ("the restore has no theorem " ^ name)) in
      if hyp th <> [] then
        failwith ("a theorem with hypotheses is named " ^ name);
      Hashtbl.add ht_table (ht_hash (concl th)) (th,k,name,ref false))
    names;
  List.length names;;

install_user_printer ("ht_quiet",ht_quiet_printer);;

Printf.printf
  "@@REPLAY-START segments=%d cpu=%.1f rss_kb=%d axioms=%d definitions=%d@@\n%!"
  (List.length ht_segments) (Sys.time()) (ht_rss_kb())
  (List.length (axioms())) (List.length (definitions()));;

(* the restore of one segment; false if it is refused *)
let ht_restore (k:int) (f:string) : bool =
  ht_cur := k;
  let l0 = !ht_linked and c0 = Sys.time() and n = ref 0 in
  let ok =
    (try
       holtrace_restore_worker (fun () -> 0.0) false true true [] f;
       n := ht_collect k f;
       true
     with e ->
       (Printf.printf "@@REPLAY-REFUSED seg=%d %s: %s@@\n%!"
          k f (Printexc.to_string e);
        false)) in
  if ok then begin
    let n = !n in
    Printf.printf "@@RESTORED seg=%d %s names_HTL=%d axiom_lines_answered=%d"
      k f n (!ht_linked - l0);
    Printf.printf " table=%d axioms=%d definitions=%d typedef_thms=%d"
      (Hashtbl.length ht_table) (List.length (axioms()))
      (List.length (definitions())) (List.length (holtrace_typedef_thms()));
    Printf.printf " cpu=%.1f rss_kb=%d@@\n%!" (Sys.time() -. c0) (ht_rss_kb());
    Gc.compact ();
    Printf.printf "@@COMPACTED seg=%d rss_kb=%d@@\n%!" k (ht_rss_kb())
  end;
  ok;;

(* Segment k: from the list, or with HT_FOLLOW=1 from the manifest as the    *)
(* tracer writes it. The replay waits for the line; the line that ends in    *)
(* "last" is the end; when the file HT_STOP exists (the tracing session has  *)
(* ended) and the manifest has no such line, the replay gives up.            *)
let ht_follow = (Sys.getenv_opt "HT_FOLLOW" = Some "1");;
let ht_stopped () : bool =
  match Sys.getenv_opt "HT_STOP" with
  | Some f -> Sys.file_exists f
  | None -> false;;
let ht_gave_up = ref false;;
let rec ht_get (k:int) : string option =
  if not ht_follow then
    (if k <= List.length ht_segments
     then Some (List.nth ht_segments (k - 1)) else None)
  else begin
    let stopped = ht_stopped () in    (* read before the manifest *)
    let l = ht_manifest () in
    let n = List.length l in
    if n >= k then Some (fst (List.nth l (k - 1)))
    else if n > 0 && snd (List.nth l (n - 1)) then None
    else if stopped then
      (Printf.printf
         "@@FOLLOW-GAVE-UP the tracing session ended without segment %d@@\n%!"
         k;
       ht_gave_up := true; None)
    else (ignore (Sys.command "sleep 20"); ht_get k)
  end;;

let ht_done = ref 0;;
let ht_all_ok =
  let rec go k =
    match ht_get k with
    | None -> not !ht_gave_up
    | Some f ->
      if ht_restore k f then (ht_done := k; go (k + 1)) else false in
  go 1;;

delete_user_printer "ht_quiet";;
(match ht_links_out with Some oc -> Stdlib.close_out oc | None -> ());;

(* how many of the names HTL_n a later segment used *)
let ht_names_used =
  Hashtbl.fold (fun _ (_,_,_,u) n -> if !u then n + 1 else n) ht_table 0;;
Printf.printf "@@NAMES written=%d used_by_a_later_segment=%d"
  (Hashtbl.length ht_table) ht_names_used;;
Printf.printf " axiom_lines_answered=%d link_failed=%d@@\n%!"
  !ht_linked !ht_link_failed;;

(* HT_THMS with HT_CHECK_THMS=1 (a trial): every theorem that the tracing    *)
(* session named in the last segment, by the MD5 of its statement            *)
let ht_names_check (file:string) : unit =
  let total = ref 0 and same = ref 0 and diff = ref 0 and missing = ref 0 in
  List.iter (fun l ->
      match String.split_on_char '\t' l with
      | [n; d; h] ->
        incr total;
        (match (try Some (holtrace_restore_name2thm n)
                with Not_found -> None) with
         | None ->
           incr missing;
           if !missing <= 5 then Printf.printf "@@NAME-MISSING %s@@\n%!" n
         | Some th ->
           if ht_digest th = d &&
              List.length (hyp th) = Stdlib.int_of_string h
           then incr same
           else begin
             incr diff;
             if !diff <= 5 then Printf.printf "@@NAME-DIFFERENT %s@@\n%!" n
           end)
      | _ -> ())
    (ht_lines file);
  Printf.printf "@@NAMES-CHECK listed=%d same=%d different=%d missing=%d@@\n%!"
    !total !same !diff !missing;;
(match Sys.getenv_opt "HT_THMS" with
 | Some f when ht_all_ok && Sys.getenv_opt "HT_CHECK_THMS" = Some "1" &&
               Sys.file_exists f -> ht_names_check f
 | _ -> ());;

(* The headline theorems, as the last segment names them and as the kernel   *)
(* of this session made them: printed; their lines with the digests of the   *)
(* statement and of the definitions under it, from this session's kernel,    *)
(* written to HT_STATEMENTS_OUT and compared with the lines of the traced    *)
(* session (HT_STATEMENTS); a statement over the core alone compared with    *)
(* the term parsed at the start.                                             *)
let ht_headlines : string list =
  ht_words (try Sys.getenv "HT_HEADLINES" with Not_found -> "");;
let ht_headlines_ok =
  if not ht_all_ok then false else begin
    let defs = ht_session_defs () in
    let traced =
      match Sys.getenv_opt "HT_STATEMENTS" with
      | Some f -> Some (if Sys.file_exists f then ht_lines f else [])
      | None -> None in
    let out =
      match Sys.getenv_opt "HT_STATEMENTS_OUT" with
      | Some f -> Some (Stdlib.open_out f)
      | None -> None in
    let same = ref 0 and diff = ref 0 and missing = ref 0 and hyps = ref 0
    and core = ref 0 and core_bad = ref 0 and over = ref 0 in
    List.iter (fun n ->
        match (try Some (holtrace_restore_name2thm n)
               with Not_found -> None) with
        | None ->
          incr missing;
          Printf.printf
            "@@HEADLINE-MISSING the last segment names no %s@@\n%!" n
        | Some th ->
          let l = ht_statement_line defs n th in
          (match out with
           | Some oc -> Printf.fprintf oc "%s\n" l
           | None -> ());
          if hyp th <> [] then incr hyps;
          ht_print_headline l;
          Printf.printf "@@THM %s %s@@\n%!" n (ht_one_line (string_of_thm th));
          if ht_over_core (concl th) then begin
            incr over;
            Printf.printf "@@OVER-CORE %s (in core_statements.txt: %b)@@\n%!" n
              (List.mem_assoc n ht_core_expected)
          end;
          (match traced with
           | Some ls when List.mem l ls -> incr same
           | Some _ ->
             incr diff;
             Printf.printf
               "@@HEADLINE-DIFFERENT %s: the traced session has no such line@@\n%!"
               n
           | None -> ());
          (match List.assoc_opt n ht_core_expected with
           | Some t ->
             let eq = (hyp th = [] && concl th = t) in
             incr core; if not eq then incr core_bad;
             Printf.printf
               "@@CORE-STATEMENT %s hypotheses=%d statement_equal=%b statement_aconv=%b@@\n%!"
               n (List.length (hyp th)) (concl th = t) (aconv (concl th) t)
           | None -> ()))
      ht_headlines;
    (match out with Some oc -> Stdlib.close_out oc | None -> ());
    Printf.printf
      "@@HEADLINES listed=%d same=%d different=%d missing=%d with_hypotheses=%d"
      (List.length ht_headlines) !same !diff !missing !hyps;
    Printf.printf " lines_of_the_traced_session=%s over_the_core=%d"
      (match traced with
       | Some ls -> string_of_int (List.length ls)
       | None -> "not_given")
      !over;
    Printf.printf " core_statements=%d core_different=%d@@\n%!" !core !core_bad;
    !diff = 0 && !missing = 0 && !hyps = 0 && !core_bad = 0 &&
    (match traced with
     | Some ls -> List.length ls = List.length ht_headlines
     | None -> true)
  end;;

(* the axioms of the session *)
List.iter (fun th ->
    Printf.printf "@@AXIOM %s@@\n%!"
      (ht_one_line (string_of_term (concl th)))) (axioms());;
Printf.printf "@@REPLAY-DONE ok=%b segments=%d axioms=%d definitions=%d"
  ht_all_ok !ht_done (List.length (axioms())) (List.length (definitions()));;
Printf.printf " typedef_thms=%d headlines_ok=%b cpu=%.1f rss_kb=%d hwm_kb=%d@@\n%!"
  (List.length (holtrace_typedef_thms())) ht_headlines_ok (Sys.time())
  (ht_rss_kb()) (ht_proc_kb "VmHWM:");;
