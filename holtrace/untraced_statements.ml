(* ========================================================================= *)
(* untraced_statements.ml: the lines of the headline theorems (name,         *)
(* hypotheses, digest of the statement, digest of the statement with its     *)
(* definitions: statement_digest.ml) from a load WITHOUT the tracer: the     *)
(* check file is loaded, as init.ml of the repository loads it, in the       *)
(* replay copy of HOL Light, whose kernel file is unchanged and in which     *)
(* HOLTrace keeps nothing but its list of the type definitions. The file is  *)
(* read from the file that -init names, behind hol.ml and                    *)
(* statement_digest.ml; the working directory is the root of the repository. *)
(* The lines must be those that the traced session, the replay and the link  *)
(* check wrote (untraced_statements.sh compares them).                       *)
(*                                                                           *)
(* Environment: HT_CHECK (the check file; default check.ml); HT_HEADLINES    *)
(* (the names of the headline theorems, blanks between); HT_STATEMENTS_OUT   *)
(* (the file that gets the lines).                                           *)
(* Lines of the log: @@LOAD-FAILED, @@HEADLINE, @@HEADLINE-MISSING,          *)
(* @@UNTRACED-END.                                                           *)
(* ========================================================================= *)

Sys.set_signal Sys.sigint Sys.Signal_ignore;;

let ht_axioms = axioms;;
Hol_loader.use_file_raise_failure := true;;
let ht_words (s:string) : string list =
  Stdlib.List.filter (fun n -> n <> "")
    (Stdlib.String.split_on_char ' '
       (Stdlib.String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c)
          s));;
let ht_check = try Sys.getenv "HT_CHECK" with Not_found -> "check.ml";;
let ht_headlines : string list =
  ht_words (try Sys.getenv "HT_HEADLINES" with Not_found -> "");;

let ht_load_ok =
  try loadt ht_check; true
  with e ->
    (Printf.printf "@@LOAD-FAILED %s@@\n%!" (Printexc.to_string e); false);;

(* the named theorems of the session, as update_database.ml lists them *)
loadt "update_database.ml";;
let ht_headline_thms : (string * thm) list =
  Stdlib.List.concat_map (fun n ->
      match Stdlib.List.assoc_opt n !theorems with
      | Some th -> [n,th]
      | None -> (Printf.printf "@@HEADLINE-MISSING %s@@\n%!" n; []))
    ht_headlines;;
let ht_statement_lines : string list =
  let defs = ht_session_defs () in
  Stdlib.List.map (fun (n,th) -> ht_statement_line defs n th)
    ht_headline_thms;;
Stdlib.List.iter ht_print_headline ht_statement_lines;;
(match Sys.getenv_opt "HT_STATEMENTS_OUT" with
 | Some f ->
   let oc = Stdlib.open_out f in
   Stdlib.List.iter (fun l -> Printf.fprintf oc "%s\n" l) ht_statement_lines;
   Stdlib.close_out oc
 | None -> ());;
Printf.printf
  "@@UNTRACED-END load_ok=%b headlines=%d of %d cpu=%.0f hwm_kb=%d axioms=%d@@\n%!"
  ht_load_ok (Stdlib.List.length ht_headline_thms)
  (Stdlib.List.length ht_headlines) (Sys.time()) (ht_proc_kb "VmHWM:")
  (Stdlib.List.length (ht_axioms()));;
