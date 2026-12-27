(* ------------------------------------------------------------------------- *)
(* Final step of the modular tensor diagonal: the specification              *)
(* tr_tensor_diagonal_phase_a (a fast host is approximated by a small fast   *)
(* soup), and the contradiction of the host diagonal with both phases at one *)
(* large scale (TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE; the host diagonal is *)
(* no hypothesis: the proof cites TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP, for *)
(* which this file also needs Tensor/tr_tensor_diagonal_host_simulate.ml).   *)
(* The two phases are proved from tr_tensor_diagonal_has_compression in      *)
(* TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP              *)
(* (Tensor/tr_tensor_diagonal_phase_a.ml) and                                *)
(* TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP                                    *)
(* (Tensor/tr_tensor_diagonal_phase_b_output.ml). The resulting statement    *)
(* ~tr_tensor_diagonal_crossing_rule is RH_PRICE_HEIGHT_NO_CROSSING          *)
(* in Tensor/rh_price_tensor_height.ml, which loads the files of the facts   *)
(* that its proof cites.                                                     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_soup.ml,               *)
(* Tensor/tr_tensor_diagonal_soup_fast.ml,                                   *)
(* Tensor/tr_tensor_diagonal_host.ml):                                       *)
(* - tr_tensor_diagonal_phase_a quantifies over valid scales s with          *)
(*   T0 <= tr_tensor_diagonal_scale_T s, over hosts (functions               *)
(*   (num->bool)->bool->num->(num->num->bool)->int) that are fast, and       *)
(*   provides a valid soup with rows, coordinates and keys in num (as        *)
(*   tr_tensor_diagonal_phase_b and TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP),  *)
(*   small and fast for phase A, close to the host at every input x of       *)
(*   tr_tensor_diagonal_scale_input s. tr_tensor_diagonal_phase_b            *)
(*   (Tensor/tr_tensor_diagonal_soup_fast.ml) quantifies over all x, which   *)
(*   is equivalent: both values only depend on x on the pids.                *)
(* - TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE is an implication from the       *)
(*   conjunction of the two phases.                                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_grammar_spec.ml";;
needs "Tensor/tr_tensor_diagonal_host.ml";;
needs "Tensor/tr_tensor_diagonal_host_simulate.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_phase_a = new_definition
 `tr_tensor_diagonal_phase_a <=>
    ?T0. !s. tr_tensor_diagonal_scale s /\ T0 <= tr_tensor_diagonal_scale_T s
         ==> !Fh. tr_tensor_diagonal_host_fast s Fh
                  ==> ?A:(num,num,num)tr_tensor_diagonal_soup.
                        tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_soup_small_a s A /\
                        tr_tensor_diagonal_soup_fast_a s A /\
                        !x. x IN tr_tensor_diagonal_scale_input s
                            ==> tr_tensor_diagonal_near (&1 / &4) (tr_tensor_diagonal_host_val s Fh x)
                                  (tr_tensor_diagonal_soup_val s A x)`;;

let TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE = prove
 (`tr_tensor_diagonal_phase_a /\ tr_tensor_diagonal_phase_b ==> F`,
  REWRITE_TAC[tr_tensor_diagonal_phase_a; tr_tensor_diagonal_phase_b] THEN
  DISCH_THEN(MP_TAC o CONJ TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "diag")
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ta:num` (LABEL_TAC "a")) (X_CHOOSE_THEN `tb:num` (LABEL_TAC "b")))) THEN
  MP_TAC(SPEC `MAX ta tb` TR_TENSOR_DIAGONAL_SCALE_EXISTS_LARGE) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:tr_tensor_diagonal_scale` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "diag" (MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fh:(num->bool)->bool->num->(num->num->bool)->int`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THEN
  REMOVE_THEN "a" (MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Fh:(num->bool)->bool->num->(num->num->bool)->int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(num,num,num)tr_tensor_diagonal_soup` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "b" (MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `A:(num,num,num)tr_tensor_diagonal_soup`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(num,num,num)tr_tensor_diagonal_soup` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "d" (MP_TAC o SPEC `B:(num,num,num)tr_tensor_diagonal_soup`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(num->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`&1 / &4 + &1 / &4`;
                 `tr_tensor_diagonal_host_val s (Fh:(num->bool)->bool->num->(num->num->bool)->int) x`;
                 `tr_tensor_diagonal_soup_val s (B:(num,num,num)tr_tensor_diagonal_soup) x`]
                TR_TENSOR_DIAGONAL_NEAR_DIAG) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_soup_val s (A:(num,num,num)tr_tensor_diagonal_soup) x` THEN
    ASM_SIMP_TAC[];
    REAL_ARITH_TAC]);;
