(* ========================================================================= *)
(* trace_load.ml: the traced load of one check file of the repository, in    *)
(* segments. It is read by the tracing copy of HOL Light (HOLTrace installed *)
(* with the tracer with cuts and the loader holtrace_loader.ml) from the     *)
(* file that -init names, behind hol.ml and statement_digest.ml              *)
(* (run_holtrace.sh writes that file). So the load is no phrase of the       *)
(* toplevel's loop, which would keep the type checker's log of the whole     *)
(* load until the phrase ends. The working directory is the root of the      *)
(* repository (with HT_HASHTT=1: the copy of its files with the pattern      *)
(* rewrite).                                                                 *)
(*                                                                           *)
(* The check file itself is loaded, as init.ml of the repository loads it:   *)
(* so the traced session prints the headline theorems, the number of their   *)
(* hypotheses and its axioms as every load of that check file does.          *)
(*                                                                           *)
(* Environment: HOLTRACE_SAVE, HOLTRACE_CUT_MB, HOLTRACE_CUT_HARD_MB (see    *)
(* the tracer); HT_CHECK (the check file; default check.ml); HT_HEADLINES    *)
(* (the names of the headline theorems, blanks between: the theorems that    *)
(* the check file prints); HT_NAMES ("headlines", the default: the headline  *)
(* theorems are named in the last segment; "all": every named theorem of the *)
(* session is, for a trial); HT_STATEMENTS (a file that gets one line per    *)
(* headline theorem: name, hypotheses, digest of the statement, digest of    *)
(* the statement with its definitions, see statement_digest.ml); HT_THMS (a  *)
(* file that gets the name, the MD5 of the statement and the number of       *)
(* hypotheses of every theorem that is named in the last segment);           *)
(* HT_MAX_FILES (a trial: the load ends after so many files behind HOL       *)
(* Light's core).                                                            *)
(* Lines of the log: @@FB, @@FE (loader); @@HTCUT, @@HTSTOP (tracer);        *)
(* @@HTGC, @@HTMEM, @@LOAD-START, @@HTSTOP-LOAD, @@LOAD-FAILED, @@LOAD-END,  *)
(* @@HEADLINE, @@HEADLINE-MISSING, @@NAMED, @@TRACE-END (this file).         *)
(* ========================================================================= *)

(* An interrupt must not reach the proof scripts as an exception.            *)
Sys.set_signal Sys.sigint Sys.Signal_ignore;;

let ht_hyp = hyp and ht_axioms = axioms;;
Hol_loader.use_file_raise_failure := true;;
let ht_env_int (s:string) (d:int) : int =
  try Stdlib.int_of_string (Sys.getenv s) with _ -> d;;
let ht_words (s:string) : string list =
  Stdlib.List.filter (fun n -> n <> "")
    (Stdlib.String.split_on_char ' '
       (Stdlib.String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c)
          s));;
let ht_max_files = ht_env_int "HT_MAX_FILES" 0;;
let ht_check = try Sys.getenv "HT_CHECK" with Not_found -> "check.ml";;
let ht_headlines : string list =
  ht_words (try Sys.getenv "HT_HEADLINES" with Not_found -> "");;
let ht_files0 = !holtrace_files_done;;

(* Memory. The resident size of a long load is its high-water mark: free     *)
(* space goes back to the system only in a compaction. The tracer compacts   *)
(* at every cut. Between two cuts this alarm (it runs at the end of a major  *)
(* collection) compacts when the resident size is above 4 GB and has grown   *)
(* by 30 per cent since the last compaction, as long as its compactions have *)
(* taken at most a fifth of the cpu time. It reads /proc (Linux); elsewhere  *)
(* it does nothing. (The check files set the space overhead of the collector *)
(* themselves.)                                                              *)
let ht_gc_base = ref (holtrace_rss_kb ());;
let ht_gc_seen = ref ((Gc.quick_stat ()).Gc.compactions);;
let ht_gc_busy = ref false;;
let ht_gc_count = ref 0;;
let ht_gc_cpu = ref 0.0;;
let ht_gc_alarm = Gc.create_alarm (fun () ->
  if not !ht_gc_busy then begin
    let c = (Gc.quick_stat ()).Gc.compactions and r = holtrace_rss_kb () in
    if c <> !ht_gc_seen then (ht_gc_seen := c; ht_gc_base := r)
    else if r > 4000000 && 10 * r > 13 * !ht_gc_base &&
            !ht_gc_cpu <= 0.2 *. Sys.time () then begin
      ht_gc_busy := true;
      let t0 = Sys.time () in
      Gc.compact ();
      ht_gc_seen := (Gc.quick_stat ()).Gc.compactions;
      ht_gc_base := holtrace_rss_kb ();
      ht_gc_cpu := !ht_gc_cpu +. (Sys.time () -. t0);
      incr ht_gc_count;
      ht_gc_busy := false;
      Printf.printf "\n@@HTGC compaction %d: resident %d kB -> %d kB@@\n%!"
        !ht_gc_count r !ht_gc_base
    end
  end);;

(* The hook behind every phrase: the cut check of the tracer, a line on the  *)
(* memory every minute of cpu time, the end of a trial.                      *)
let ht_last_mem = ref 0.0;;
let ht_mem_line () =
  Printf.printf
    "@@HTMEM cpu=%.0f rss_kb=%d seg=%d seg_mb=%d total_mb=%d files=%d phrases=%d@@\n%!"
    (Sys.time()) (holtrace_rss_kb()) (holtrace_segment())
    (holtrace_segment_bytes() / 1000000) (holtrace_total_bytes() / 1000000)
    (!holtrace_files_done - ht_files0) !holtrace_phrases_done;;
holtrace_phrase_hook := (fun () ->
  holtrace_cut_check ();
  let c = Sys.time() in
  if c -. !ht_last_mem >= 60.0 then (ht_last_mem := c; ht_mem_line ());
  if not !holtrace_loader_stop && ht_max_files > 0 &&
     !holtrace_files_done - ht_files0 >= ht_max_files
  then begin
    holtrace_loader_stop := true;
    Printf.printf "@@HTSTOP-LOAD the trial ends here@@\n%!"; ht_mem_line ()
  end);;

(* The load. A file that fails ends it.                                      *)
Printf.printf "@@LOAD-START %s cpu=%.0f files_before=%d max_files=%d@@\n%!"
  ht_check (Sys.time()) ht_files0 ht_max_files;;
let ht_load_ok =
  try loadt ht_check; true
  with e ->
    (Printf.printf "@@LOAD-FAILED %s@@\n%!" (Printexc.to_string e); false);;
Printf.printf
  "@@LOAD-END ok=%b stopped=%b files=%d phrases=%d cpu=%.0f axioms=%d@@\n%!"
  ht_load_ok !holtrace_loader_stop (!holtrace_files_done - ht_files0)
  !holtrace_phrases_done (Sys.time()) (Stdlib.List.length (ht_axioms()));;
ht_mem_line ();;
holtrace_phrase_hook := holtrace_cut_check;;
holtrace_loader_stop := false;;

(* The named theorems of the session (the list that update_database.ml       *)
(* makes), each name once (as holtrace_namethm takes them: for a name that   *)
(* the list has twice, the one that comes first in the reversed list).       *)
loadt "update_database.ml";;
let ht_all_named : (string * thm) list =
  let seen = Stdlib.Hashtbl.create 100000 in
  Stdlib.List.filter (fun (n,_) ->
      if Stdlib.Hashtbl.mem seen n then false
      else (Stdlib.Hashtbl.add seen n (); true))
    (Stdlib.List.rev !theorems);;

(* The headline theorems: a line of the log and a line of HT_STATEMENTS for  *)
(* each, with the digest of its statement and of the definitions under it,   *)
(* as this session's kernel holds them.                                      *)
let ht_headline_thms : (string * thm) list =
  Stdlib.List.concat_map (fun n ->
      match Stdlib.List.assoc_opt n ht_all_named with
      | Some th -> [n,th]
      | None -> (Printf.printf "@@HEADLINE-MISSING %s@@\n%!" n; []))
    ht_headlines;;
let ht_statement_lines : string list =
  let defs = ht_session_defs () in
  Stdlib.List.map (fun (n,th) -> ht_statement_line defs n th)
    ht_headline_thms;;
Stdlib.List.iter ht_print_headline ht_statement_lines;;
(match Sys.getenv_opt "HT_STATEMENTS" with
 | Some f ->
   let oc = Stdlib.open_out f in
   Stdlib.List.iter (fun l -> Printf.fprintf oc "%s\n" l) ht_statement_lines;
   Stdlib.close_out oc
 | None -> ());;

(* The names of the last segment: the headline theorems, or with             *)
(* HT_NAMES=all every named theorem of the session. Then the trace is        *)
(* closed.                                                                   *)
let ht_named : (string * thm) list =
  match (try Sys.getenv "HT_NAMES" with Not_found -> "headlines") with
  | "all" -> ht_all_named
  | _ ->
    Stdlib.List.filter (fun (n,_) -> Stdlib.List.mem n ht_headlines)
      ht_all_named;;
(match Sys.getenv_opt "HT_THMS" with
 | Some f ->
   let oc = Stdlib.open_out f in
   Stdlib.List.iter (fun (n,th) ->
       Printf.fprintf oc "%s\t%s\t%d\n" n (ht_digest th)
         (Stdlib.List.length (ht_hyp th)))
     ht_named;
   Stdlib.close_out oc
 | None -> ());;
Printf.printf
  "@@NAMED theorems=%d with_hypotheses=%d headlines=%d of %d cpu=%.0f@@\n%!"
  (Stdlib.List.length ht_named)
  (Stdlib.List.length
     (Stdlib.List.filter (fun (_,th) -> ht_hyp th <> []) ht_named))
  (Stdlib.List.length ht_headline_thms) (Stdlib.List.length ht_headlines)
  (Sys.time());;
Stdlib.List.iter holtrace_nameonethm ht_named;;
holtrace_stop();;
Printf.printf
  "@@TRACE-END load_ok=%b cpu=%.0f rss_kb=%d hwm_kb=%d segments=%d total_mb=%d axioms=%d@@\n%!"
  ht_load_ok (Sys.time()) (holtrace_rss_kb()) (ht_proc_kb "VmHWM:")
  (holtrace_segment()) (holtrace_total_bytes() / 1000000)
  (Stdlib.List.length (ht_axioms()));;
