(* ========================================================================= *)
(* Hilbert's tenth problem over Q: local completeness of the congruence      *)
(* test.                                                                     *)
(*                                                                           *)
(* The points h10_pt n of the curve E: y^2 = x^3 - d^2 x over F = Q(sqrt 2)  *)
(* represent the integers n. Over L = Q(sqrt 2, i) the auxiliary points      *)
(* h10_aux(m,n) = [m + n i]P0, P0 = h10_pt 1, enter the test of H10/defs.ml: *)
(* a triple of auxiliary points passes at a prime ideal P of L if its nine   *)
(* test values lie in P (h10_passes), and a passing triple forces the        *)
(* residue characteristic to divide n1^2 - n2. This file proves the converse *)
(* at the primes that the construction uses, after M. Bhargava and           *)
(* A. Burungale, "A Diophantine definition of Z in Q" (arXiv 2611.16130,     *)
(* Lemma 5.2) and "Hilbert's tenth problem over number fields" (arXiv        *)
(* 2612.08971, Lemma 3.6).                                                   *)
(*                                                                           *)
(* Let p be a prime number with p = 1 (mod 8) and p = 3 (mod 7), and P a     *)
(* prime of L above p. The residue field has p elements, and the reduction   *)
(* of the conjugate curve E' is the quadratic twist of that of E by a        *)
(* non-square, because 7 is not a square modulo p.                           *)
(*                                                                           *)
(* - H10_LOCAL_FROBENIUS: there are integers u, v with p = u^2 + v^2, u odd  *)
(*   and v even, such that [1 - (u + v i)] maps the points of E over L, and  *)
(*   [1 + (u + v i)] those of E', into the kernel of reduction at P.         *)
(* - H10_LOCAL_MULTIPLIERS: so g = (1 - (u + v i)) / 2 and h = 1 - g are     *)
(*   Gaussian integers, neither of them 0, such that [g] of every point      *)
(*   h10_pt j and [h] of its conjugate reduce to O at P; the points h10_pt j *)
(*   are doubles.                                                            *)
(* - H10_PASSES_KERNEL: at a prime P of L above any prime number p, let      *)
(*   U = h10_aux(m,n) and V the conjugate of P0 - U. If U and V are not O    *)
(*   and reduce to O at P, and p divides n1^2 - n2, then the triple          *)
(*   (U,[n1]U,[n2]U) passes at P: to first order the parameters of [n]U and  *)
(*   [n]V are n times those of U and V.                                      *)
(* - H10_PASSES_MULTIPLIER, H10_PASSES_EXISTS: at P above p as above, one    *)
(*   multiplier (m,n) gives a passing triple for all n1, n2 with p dividing  *)
(*   n1^2 - n2.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

(* The first-order laws and the reduction of the Gaussian action, the curve  *)
(* of the construction, the field L and its primes, the curves over L, the   *)
(* definitions of the test and the model. The files of Elliptic/ come first, *)
(* so that the files below them are read with the overloading of a new       *)
(* session; the files of H10/ end with the real numbers prioritized.         *)

needs "Elliptic/formalgroup.ml";;
needs "Elliptic/gauss.ml";;
needs "Elliptic/autcomb.ml";;
needs "Elliptic/h10curve.ml";;
needs "Elliptic/nfauto.ml";;
needs "Elliptic/gaussreduce.ml";;
needs "H10/defs.ml";;
needs "H10/lfield.ml";;
needs "H10/lprimes.ml";;
needs "H10/lcurve.ml";;
needs "H10/model.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two curves over L and iota in the shape of the general theorems;      *)
(* integer multiples inside the action of the Gaussian integers.             *)
(* ------------------------------------------------------------------------- *)

let HLC_SHAPE = prove
 (`(sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field,((-- &11243,&7950),(&0,&0)),ring_0 sqrt2i_field) =
   h10q_lcurve /\
   (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field,((-- &11243,-- &7950),(&0,&0)),
    ring_0 sqrt2i_field) =
   h10q_lccurve /\
   (((&0,&0),(&1,&0)),ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field) =
   h10q_liota`,
  REWRITE_TAC[h10q_lcurve; h10q_lccurve; h10q_liota; SQRT2I_FIELD_CLAUSES]);;

let HLC_SETUP = prove
 (`field sqrt2i_field /\ number_field sqrt2i_field /\
   ring_0 sqrt2i_field IN ring_carrier sqrt2i_field /\
   ((-- &11243,&7950),(&0,&0)) IN ring_carrier sqrt2i_field /\
   ((-- &11243,-- &7950),(&0,&0)) IN ring_carrier sqrt2i_field /\
   ((&0,&0),(&1,&0)) IN ring_carrier sqrt2i_field /\
   ring_pow sqrt2i_field ((&0,&0),(&1,&0)) 2 =
   ring_neg sqrt2i_field (ring_1 sqrt2i_field)`,
  SIMP_TAC[SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_I; SQRT2I_FIELD_CLAUSES;
    RATIONAL_CLOSED]);;

let HLC_COMB_ZPOW = prove
 (`(!m n j Q. ec_curve h10q_lcurve Q
              ==> ec_aut_comb h10q_lcurve h10q_liota (m,n)
                    (group_zpow (ec_group h10q_lcurve) Q j) =
                  ec_aut_comb h10q_lcurve h10q_liota (j * m,j * n) Q) /\
   (!m n j Q. ec_curve h10q_lccurve Q
              ==> ec_aut_comb h10q_lccurve h10q_liota (m,n)
                    (group_zpow (ec_group h10q_lccurve) Q j) =
                  ec_aut_comb h10q_lccurve h10q_liota (j * m,j * n) Q)`,
  ASM_SMT_TAC[H10Q_LCURVE_GROUP; HLC_SHAPE; EC_AUT_COMB_ZPOW; HLC_SETUP; IN]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius endomorphism at a prime above p = 1 (mod 8), p = 3 (mod 7), *)
(* and the two multipliers.                                                  *)
(* ------------------------------------------------------------------------- *)

let H10_LOCAL_FROBENIUS = prove
 (`!p P. prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
         prime_ideal (ring_of_integers sqrt2i_field) P /\
         ring_of_num sqrt2i_field p IN P
         ==> ?u v:int.
               &p = u pow 2 + v pow 2 /\
               ~(&2 divides u) /\ &2 divides v /\
               (!Q. ec_curve h10q_lcurve Q
                    ==> nf_ec_filt sqrt2i_field P 1
                          (ec_aut_comb h10q_lcurve h10q_liota
                                       (&1 - u,--v) Q)) /\
               (!Q. ec_curve h10q_lccurve Q
                    ==> nf_ec_filt sqrt2i_field P 1
                          (ec_aut_comb h10q_lccurve h10q_liota
                                       (&1 + u,v) Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SQRT2I_SPLIT_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SQRT2I_GOOD_REDUCTION) THEN
  ASM_SIMP_TAC[SWF_CLASS_FACTS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SQRT2I_REDUCED_COEFFS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SWF_CLASS_FACTS]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "d" (el 3 ths) THEN LABEL_TAC "d'" (el 4 ths) THEN
    LABEL_TAC "par" (el 6 ths) THEN LABEL_TAC "tw" (el 9 ths) THEN
    LABEL_TAC "sq" (el 10 ths)) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(nf_residue_field sqrt2i_field P)
        ==> ~(ring_pow (nf_residue_field sqrt2i_field P) y 2 =
              ring_div (nf_residue_field sqrt2i_field P)
                (nf_residue sqrt2i_field P ((&75,&53),(&0,&0)))
                (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SWF_SEVEN_NONSQUARE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
    `((-- &11243,&7950),(&0,&0)):(real#real)#(real#real)`;
    `((&0,&0),(&1,&0)):(real#real)#(real#real)`]
   NF_EC_GAUSSIAN_FROBENIUS) THEN
  ASM_SMT_TAC[HLC_SETUP; HLC_SHAPE; RING_DIV; SWF_CLASS_FACTS]);;

let H10_LOCAL_MULTIPLIERS = prove
 (`!p P. prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
         prime_ideal (ring_of_integers sqrt2i_field) P /\
         ring_of_num sqrt2i_field p IN P
         ==> ?m n:int.
               ~(m = &0 /\ n = &0) /\ ~(m = &1 /\ n = &0) /\
               (!j. nf_ec_filt sqrt2i_field P 1
                      (ec_aut_comb h10q_lcurve h10q_liota (m,n)
                         (h10_lift(h10_pt j)))) /\
               (!j. nf_ec_filt sqrt2i_field P 1
                      (ec_aut_comb h10q_lccurve h10q_liota (&1 - m,--n)
                         (ec_map sqrt2i_sigma (h10_lift(h10_pt j)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL H10_LOCAL_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))))) THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC o MATCH_MP SNT_INT_ODD) THEN
  SUBGOAL_THEN `~(a:int = &0 /\ b:int = &0) /\ ~(a:int = -- &1 /\ b:int = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--a:int`; `--b:int`] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(a:int = &0 /\ b:int = &0)` THEN INT_ARITH_TAC;
    UNDISCH_TAC `~(a:int = -- &1 /\ b:int = &0)` THEN INT_ARITH_TAC;
    X_GEN_TAC `j:int` THEN
    X_CHOOSE_THEN
     `S:(((real#real)#(real#real))#((real#real)#(real#real)))option`
     STRIP_ASSUME_TAC (SPEC `j:int` H10_LIFT_HALF) THEN
    ASM_SMT_TAC[HLC_COMB_ZPOW];
    X_GEN_TAC `j:int` THEN
    X_CHOOSE_THEN
     `S:(((real#real)#(real#real))#((real#real)#(real#real)))option`
     STRIP_ASSUME_TAC (SPEC `j:int` H10_LIFT_HALF) THEN
    ASM_SMT_TAC[HLC_COMB_ZPOW]]);;

(* ------------------------------------------------------------------------- *)
(* A reference pair in the kernels of reduction gives passing triples.       *)
(* ------------------------------------------------------------------------- *)

let H10_PASSES_KERNEL = prove
 (`!p P m n n1 n2.
        prime p /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        ~(h10_aux(m,n) = NONE) /\
        ~(h10_cpt (h10_pt(&1)) (h10_aux(m,n)) = NONE) /\
        nf_ec_filt sqrt2i_field P 1 (h10_aux(m,n)) /\
        nf_ec_filt sqrt2i_field P 1
          (h10_cpt (h10_pt(&1)) (h10_aux(m,n))) /\
        (&p:int) divides (n1 pow 2 - n2)
        ==> h10_passes P (h10_pt n1,h10_pt n2)
              (h10_aux(m,n),h10_aux(m * n1,n * n1),h10_aux(m * n2,n * n2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
                 `p:num`] NF_PRIME_OVER) THEN
  ASM_REWRITE_TAC[HLC_SETUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j. nf_ec_filt sqrt2i_field P 1 (h10_aux(m * j,n * j))) /\
    (!j. nf_ec_filt sqrt2i_field P 1
           (h10_cpt (h10_pt j) (h10_aux(m * j,n * j))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SVI_FILT_ZPOW; HLC_SETUP; HLC_SHAPE; H10_AUX_CURVE;
     H10_AUX_ZPOW; H10_CPT_ZPOW; HMD_COEFF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
    `ring_0 sqrt2i_field`;
    `((-- &11243,&7950),(&0,&0)):(real#real)#(real#real)`;
    `ring_0 sqrt2i_field`; `ring_0 sqrt2i_field`;
    `((-- &11243,-- &7950),(&0,&0)):(real#real)#(real#real)`;
    `ring_0 sqrt2i_field`; `h10_aux(m,n)`;
    `h10_cpt (h10_pt(&1)) (h10_aux(m,n))`; `n1:int`; `n2:int`]
   NF_EC_LOCAL_TEST_MULTIPLES) THEN
  ASM_SIMP_TAC[HLC_SETUP; HLC_SHAPE; H10_AUX_CURVE; H10_AUX_ZPOW;
                  H10_CPT_ZPOW; HMD_COEFF] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[h10_passes; h10_triple; h10_tvals; ALL; h10_tq;
    H10_RHO_FILT] THEN MESON_TAC[]);;

let H10_PASSES_MULTIPLIER = prove
 (`!p P. prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
         prime_ideal (ring_of_integers sqrt2i_field) P /\
         ring_of_num sqrt2i_field p IN P
         ==> ?m n:int.
               !n1 n2. (&p:int) divides (n1 pow 2 - n2)
                       ==> h10_passes P (h10_pt n1,h10_pt n2)
                             (h10_aux(m,n),h10_aux(m * n1,n * n1),
                              h10_aux(m * n2,n * n2))`,
  ASM_SMT_TAC[H10_LOCAL_MULTIPLIERS; h10_aux; H10_CPT_AUX;
    H10_PASSES_KERNEL; H10_AUX_EQ_NONE]);;

let H10_PASSES_EXISTS = prove
 (`!p P n1 n2.
        prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        (&p:int) divides (n1 pow 2 - n2)
        ==> ?u. h10_passes P (h10_pt n1,h10_pt n2) u`,
  ASM_SMT_TAC[H10_PASSES_MULTIPLIER]);;
