(* ------------------------------------------------------------------------- *)
(* The diagonal host (specification): the information supplied to a local    *)
(* tensor of a hypercube host (header: pid, input bit, pin; and the incident *)
(* cables) with its codecs, and simple deterministic hosts                   *)
(* (tr_tensor_diagonal_host_fast). The statement that some fast host has     *)
(* value one plus the value of any small fast soup, at some input, is the    *)
(* theorem TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP in                          *)
(* Tensor/tr_tensor_diagonal_host_simulate.ml.                               *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_soup.ml and                     *)
(* Tensor/tr_tensor_diagonal_soup_fast.ml):                                  *)
(* - Headers and invocations are the sets tr_tensor_diagonal_scale_header s  *)
(*   and tr_tensor_diagonal_scale_invoc s of tuples; a host is a function    *)
(*   (num->bool)->bool->num->(num->num->bool)->int (only its values on the   *)
(*   typed arguments matter).                                                *)
(* - tr_tensor_diagonal_host_fast bounds the values on typed arguments       *)
(*   (pids, pins, cables); its digits are taken with carrier the invocation  *)
(*   codec domain.                                                           *)
(* - TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP quantifies over valid scales and  *)
(*   over soups with rows, coordinates and keys in num (as                   *)
(*   tr_tensor_diagonal_phase_b in Tensor/tr_tensor_diagonal_soup_fast.ml);  *)
(*   the input it provides is a member of tr_tensor_diagonal_scale_input s.  *)
(* - TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS gives the validity and the domains *)
(*   of the codecs.                                                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_soup_fast.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_scale_header = new_definition
 `tr_tensor_diagonal_scale_header s =
    tr_tensor_diagonal_scale_pid s CROSS ((:bool) CROSS tr_tensor_diagonal_scale_pin s)`;;

let tr_tensor_diagonal_scale_invoc = new_definition
 `tr_tensor_diagonal_scale_invoc s = tr_tensor_diagonal_scale_header s CROSS tr_tensor_diagonal_scale_cables s`;;

let tr_tensor_diagonal_scale_pid_codec = new_definition
 `tr_tensor_diagonal_scale_pid_codec s = tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_scale_L s}`;;

let tr_tensor_diagonal_scale_pin_codec = new_definition
 `tr_tensor_diagonal_scale_pin_codec s = tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_D s + 1)`;;

let tr_tensor_diagonal_scale_header_codec = new_definition
 `tr_tensor_diagonal_scale_header_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_scale_pid_codec s)
      (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool (tr_tensor_diagonal_scale_pin_codec s))`;;

let tr_tensor_diagonal_scale_cables_codec = new_definition
 `tr_tensor_diagonal_scale_cables_codec s =
    tr_tensor_diagonal_codec_pi {i:num | i < tr_tensor_diagonal_scale_L s}
      (\i. tr_tensor_diagonal_codec_word {j:num | j < tr_tensor_diagonal_scale_n s})`;;

let tr_tensor_diagonal_scale_invoc_codec = new_definition
 `tr_tensor_diagonal_scale_invoc_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_scale_header_codec s) (tr_tensor_diagonal_scale_cables_codec s)`;;

let TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_pid_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_pid_codec s) = tr_tensor_diagonal_scale_pid s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_pin_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_pin_codec s) = tr_tensor_diagonal_scale_pin s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_header_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s) = tr_tensor_diagonal_scale_header s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_cables_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_cables_codec s) = tr_tensor_diagonal_scale_cables s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_invoc_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_invoc_codec s) = tr_tensor_diagonal_scale_invoc s`,
    GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_pid_codec s) /\
                tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_pin_codec s) /\
                tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_cables_codec s)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_scale_pid_codec; tr_tensor_diagonal_scale_pin_codec;
     tr_tensor_diagonal_scale_cables_codec; TR_TENSOR_DIAGONAL_CODEC_FIN;
     TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_CODEC_PI];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_header_codec; tr_tensor_diagonal_scale_invoc_codec;
               TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_BOOL] THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_pid_codec; tr_tensor_diagonal_scale_pin_codec;
              tr_tensor_diagonal_scale_cables_codec; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_word;
              tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_bool;
              tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_scale_pid; tr_tensor_diagonal_scale_pin;
              tr_tensor_diagonal_scale_header; tr_tensor_diagonal_scale_invoc; tr_tensor_diagonal_scale_cables]);;

let tr_tensor_diagonal_host_run = new_definition
 `tr_tensor_diagonal_host_run (Fh:(num->bool)->bool->num->(num->num->bool)->int)
                (x:((num->bool)#bool#num)#(num->num->bool)) =
    Fh (FST (FST x)) (FST (SND (FST x))) (SND (SND (FST x))) (SND x)`;;

let tr_tensor_diagonal_host_fast = new_definition
 `tr_tensor_diagonal_host_fast s (Fh:(num->bool)->bool->num->(num->num->bool)->int) <=>
    (!p b i c. p IN tr_tensor_diagonal_scale_pid s /\ i IN tr_tensor_diagonal_scale_pin s /\
               c IN tr_tensor_diagonal_scale_cables s
               ==> abs (Fh p b i c) <= &1) /\
    tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_B s 50)
      (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_invoc_codec s))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_invoc_codec s))
      (tr_tensor_diagonal_scale_B s (10 EXP 1200)) (tr_tensor_diagonal_host_run Fh)`;;
