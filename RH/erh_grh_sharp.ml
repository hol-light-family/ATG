(* ========================================================================= *)
(* The trivial zeros of the Dedekind zeta continuation at the negative       *)
(* integers, exactly.                                                        *)
(*                                                                           *)
(*   ERH_GRH_DEDEKIND_ZETA_NEG_ZEROS                                         *)
(*   |- !k g n. number_field k /\ g holomorphic_on (:complex) /\             *)
(*              (!s. &1 < Re s ==> g s = (s - Cx(&1)) dedekind_zeta k s) /\  *)
(*              1 <= n                                                       *)
(*              ==> (g(--Cx(&n)) = Cx(&0) <=>                                *)
(*                   EVEN n \/ ~(complex_infinite_places k = {}))            *)
(*                                                                           *)
(* (k:A ring; products are written as juxtaposition in the comments.) With   *)
(* r1 real and r2 complex places, the Dedekind zeta function of k has a      *)
(* zero of order r1 + r2 at -2m (m >= 1) and of order r2 at the negative     *)
(* odd integers, so -n is a zero iff n is even or r2 > 0; the factor s - 1   *)
(* does not vanish there.                                                    *)
(* Route:                                                                    *)
(*  - a zero of g at -n is a zero of the Gamma factor                        *)
(*    G = erh_tate_arch_gamma k {} (ERH_GRH_CONTINUATION_LEFT_ZEROS of       *)
(*    RH/grh_strong_erh.ml), whose zeros are known exactly                   *)
(*    (ERH_GRH_GAMMA_ZEROS);                                                 *)
(*  - conversely, if G(-n) = 0 then Q(-n) = inv(c0 G(-n)) / (-n) = 0 for     *)
(*    the continuation h = Q Zt of ERH_GRH_TATE_TRIVIAL_DATA                 *)
(*    (RH/erh_grh_tate.ml), and g = h by the identity theorem.               *)
(*                                                                           *)
(* Lemmas (used also for the sharp form at 0, RH/grh_sharp_zero.ml):         *)
(*   ERH_GRH_SHARP_CONTINUATION   an entire g with                           *)
(*       g s = (s - 1) dedekind_zeta k s on Re s > 1 is an                   *)
(*       erh_is_continuation (g(1) <> 0 through                              *)
(*       ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE and uniqueness);               *)
(*   ERH_GRH_SHARP_EQ_EULER (it stands in RH/erh_tate_polar.ml)   a          *)
(*       continuation equals every entire h with h(s) / (s - 1) the Euler    *)
(*       product of the trivial character on Re s > 1.                       *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/erh_tate_polar.ml";;
needs "RH/erh_grh_tate.ml";;
needs "RH/grh_strong_erh.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Every entire continuation of (s - 1) dedekind_zeta k s is an              *)
(* erh_is_continuation.                                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_CONTINUATION = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> erh_is_continuation k g`,
  ASM_SMT_TAC[ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE; erh_is_continuation;
    ERH_IS_CONTINUATION_EQ_OF_AGREES]);;

(* ------------------------------------------------------------------------- *)
(* The sharp form at the negative integers.                                  *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DEDEKIND_ZETA_NEG_ZEROS = prove
 (`!(k:A ring) g n.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
        1 <= n
        ==> (g(--Cx(&n)) = Cx(&0) <=>
             EVEN n \/ ~(complex_infinite_places k = {}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `erh_is_continuation (k:A ring) g` ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_GRH_SHARP_CONTINUATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `--Cx(&n)`] ERH_GRH_GAMMA_ZEROS) THEN
  ASM_SIMP_TAC[COMPLEX_EQ_NEG2; CX_INJ; REAL_OF_NUM_EQ; UNWIND_THM1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[ERH_GRH_CONTINUATION_LEFT_ZEROS; ERH_GRH_TATE_TRIVIAL_DATA;
    ERH_GRH_SHARP_EQ_EULER; COMPLEX_MUL_RZERO; COMPLEX_INV_0; complex_div;
    COMPLEX_MUL_LZERO; RE_NEG; RE_CX]);;
