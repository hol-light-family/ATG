(* ========================================================================= *)
(* The p-th power map on the filtration of the units of a ring by the        *)
(* principal units of an ideal.                                              *)
(*                                                                           *)
(* Let r be a ring with an ideal m, U l = principal_units r m l the units    *)
(* congruent to 1 modulo m^l (FLT/localfield_units.ml), and p a prime number *)
(* that lies in m^e. For y in r there is g with                              *)
(*   (1 + y)^p = 1 + p y (1 + y g) + y^p                                     *)
(* (RING_PRIME_POW_ONE_ADD), so the p-th power maps U n into U k for         *)
(* k <= p n and k <= n + e (PRINCIPAL_UNITS_PRIME_POW_GEN).                  *)
(*                                                                           *)
(* This is the first step of the classical study of the p-th power map on    *)
(* the unit filtration of a local field (Fesenko and Vostokov, Local Fields  *)
(* and Their Extensions, Chapter I, Section 5).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 53 theorems of this file are kept.   *)

let dvr_unit_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localfield_units.ml";;
type_invention_error := false;;
type_invention_error := true;;

let dvr_unit_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The p-th power of a unit of level n. From the binomial theorem at a prime *)
(* exponent (1 + y)^p = 1 + p y (1 + y g) + y^p: for p in m^e the two        *)
(* summands lie in m^(e + n) and m^(p n).                                    *)
(* ------------------------------------------------------------------------- *)

let RING_PRIME_POW_ONE_ADD = prove
 (`!(r:A ring) p y.
        prime p /\ y IN ring_carrier r
        ==> ?g. g IN ring_carrier r /\
                ring_pow r (ring_add r (ring_1 r) y) p =
                ring_add r
                 (ring_add r (ring_1 r)
                   (ring_mul r (ring_of_num r p)
                     (ring_mul r y
                       (ring_add r (ring_1 r) (ring_mul r y g)))))
                 (ring_pow r y p)`,
  ASM_SMT_TAC[RING_PRIME_POW_ADD_SPLIT; RING_1; RING_POW_ONE]);;

let PRINCIPAL_UNITS_PRIME_POW_GEN_LEMMA_1 = prove
 (`!(r:A ring) j a b.
      ring_ideal r j /\ a IN j /\ b IN j
      ==> ring_sub r (ring_add r (ring_add r (ring_1 r) a) b) (ring_1 r)
          IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_RULE
   `ring_sub r (ring_add r (ring_add r (ring_1 r) a) b) (ring_1 r):A =
    ring_add r a b`]);;

let PRINCIPAL_UNITS_PRIME_POW_GEN = prove
 (`!(r:A ring) m p e n k x.
        ring_ideal r m /\ prime p /\ ring_of_num r p IN ideal_pow r m e /\
        x IN principal_units r m n /\ k <= p * n /\ k <= n + e
        ==> ring_pow r x p IN principal_units r m k`,
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_POW] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l (z:A). i <= l /\ z IN ideal_pow r m l ==> z IN ideal_pow r m i`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `l:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y:A. y IN ring_carrier r /\ y IN ideal_pow r m n /\
          x = ring_add r (ring_1 r) y`
  (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [EXISTS_TAC `ring_sub r x (ring_1 r):A` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_PRIME_POW_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN_LEMMA_1 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `e + n:num` THEN
    ASM_SMT_TAC[RING_MUL_IN_IDEAL_POW; RING_IDEAL_IMP_SUBSET;
      IN_RING_IDEAL_RMUL; RING_IDEAL_IDEAL_POW; RING_ADD; RING_1; RING_MUL];
    USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `n * p:num` THEN
    ASM_SMT_TAC[IDEAL_POW_MUL; RING_IDEAL_IMP_SUBSET;
      RING_POW_IN_IDEAL_POW; RING_IDEAL_IDEAL_POW]]);;

the_interface := dvr_unit_levels_saved_interface;;
type_invention_error := dvr_unit_levels_saved_tie;;
