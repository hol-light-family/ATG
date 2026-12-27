(* ========================================================================= *)
(* Endomorphisms of an elliptic curve E over a field F, as points of E over  *)
(* the function field L = F(E).                                              *)
(*                                                                           *)
(* A point p of E(L) is a rational map from E to E. Composition p o q is     *)
(* substitution of q into p (ec_fcomp), and the degree of p is its height    *)
(* (ec_fdeg). An endomorphism (ec_fendo) is an odd point p, that is sigma(p) *)
(* = -p, such that composition with p is additive. Every morphism fixing the *)
(* origin has this property, but that rigidity fact needs divisors and is    *)
(* not used. The endomorphisms contain the multiplications by n and are      *)
(* closed under sums and composition (EC_FENDO_GROUP, EC_FENDO_FCOMP). The   *)
(* degree is multiplicative, and it vanishes only at 0 (EC_FENDO_DEG).       *)
(*                                                                           *)
(* Every endomorphism alpha satisfies alpha^2 - t alpha + d = 0, where d =   *)
(* deg(alpha) and t = deg(alpha + 1) - d - 1 is its trace                    *)
(* (EC_FENDO_CHAR_EQ). The proof is Manin's argument from hasse.ml with      *)
(* three generators. The height is a ternary quadratic form on the           *)
(* combinations of alpha^2, alpha and 1, all of which are endomorphisms. Its *)
(* values on a basis follow from d and t, using the substitution for alpha - *)
(* 1 for the value at alpha^2 - 1. The form vanishes at alpha^2 - t alpha +  *)
(* d, and an endomorphism of degree 0 is 0.                                  *)
(*                                                                           *)
(* A multiple n alpha is 0 only for n = 0 or alpha = 0, a composition of two *)
(* endomorphisms is 0 only if one of them is (EC_FENDO_ZPOW_EQ_ID,           *)
(* EC_FENDO_FCOMP_EQ_ID), and t^2 <= 4 d (EC_FTRACE_BOUND).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 64 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/eccomp.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecend_iface = !the_interface;;
let ellport_ecend_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Ternary quadratic forms and group algebra for two and three generators.   *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FORM_PARALLELOGRAM_3 = prove
 (`!Q:int->int->int->int.
        (!m1 n1 k1 m2 n2 k2.
            Q (m1 + m2) (n1 + n2) (k1 + k2) + Q (m1 - m2) (n1 - n2) (k1 - k2) =
            &2 * Q m1 n1 k1 + &2 * Q m2 n2 k2)
        ==> !m n k.
             Q m n k =
             Q (&1) (&0) (&0) * m pow 2 + Q (&0) (&1) (&0) * n pow 2 +
             Q (&0) (&0) (&1) * k pow 2 +
             (Q (&1) (&1) (&0) - Q (&1) (&0) (&0) - Q (&0) (&1) (&0)) * m * n +
             (Q (&1) (&0) (&1) - Q (&1) (&0) (&0) - Q (&0) (&0) (&1)) * m * k +
             (Q (&0) (&1) (&1) - Q (&0) (&1) (&0) - Q (&0) (&0) (&1)) * n * k`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `g = \m n k:int. (Q:int->int->int->int) m n k -
          (Q (&1) (&0) (&0) * m pow 2 + Q (&0) (&1) (&0) * n pow 2 +
           Q (&0) (&0) (&1) * k pow 2 +
           (Q (&1) (&1) (&0) - Q (&1) (&0) (&0) - Q (&0) (&1) (&0)) * m * n +
           (Q (&1) (&0) (&1) - Q (&1) (&0) (&0) - Q (&0) (&0) (&1)) * m * k +
           (Q (&0) (&1) (&1) - Q (&0) (&1) (&0) - Q (&0) (&0) (&1)) * n * k)`
  THEN
  SUBGOAL_THEN `!m n k. (g:int->int->int->int) m n k = &0` MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`; `k:int`]) THEN
    EXPAND_TAC "g" THEN INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `!m1 n1 k1 m2 n2 k2.
        (g:int->int->int->int) (m1 + m2) (n1 + n2) (k1 + k2) +
        g (m1 - m2) (n1 - n2) (k1 - k2) =
        &2 * g m1 n1 k1 + &2 * g m2 n2 k2`
  (LABEL_TAC "L") THENL
   [EXPAND_TAC "g" THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m1:int`; `n1:int`; `k1:int`; `m2:int`; `n2:int`; `k2:int`]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:int->int->int->int) (&1) (&0) (&0) = &0 /\ g (&0) (&1) (&0) = &0 /\
    g (&0) (&0) (&1) = &0 /\ g (&1) (&1) (&0) = &0 /\
    g (&1) (&0) (&1) = &0 /\ g (&0) (&1) (&1) = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!m n. (g:int->int->int->int) m n (&0) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPEC `\m n. (g:int->int->int->int) m n (&0)`
      QUADRATIC_FORM_PARALLELOGRAM) THEN
    ASM_SMT_TAC[INT_SUB_REFL; INT_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m k. (g:int->int->int->int) m (&0) k = &0` ASSUME_TAC THENL
   [MP_TAC(ISPEC `\m k. (g:int->int->int->int) m (&0) k`
      QUADRATIC_FORM_PARALLELOGRAM) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n k. (g:int->int->int->int) (&0) n k = &0` ASSUME_TAC THENL
   [MP_TAC(ISPEC `\n k. (g:int->int->int->int) (&0) n k`
      QUADRATIC_FORM_PARALLELOGRAM) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. (g:int->int->int->int) m n (&1) = &0` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "L" (MP_TAC o SPECL
     [`m:int`; `n:int`; `&0:int`; `&0:int`; `&0:int`; `&1:int`]) THEN
    USE_THEN "L" (MP_TAC o SPECL
     [`m:int`; `&0:int`; `&1:int`; `&0:int`; `n:int`; `&0:int`]) THEN
    USE_THEN "L" (MP_TAC o SPECL
     [`m:int`; `&0:int`; `&0:int`; `&0:int`; `--n:int`; `&1:int`]) THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_SUB_RZERO; INT_SUB_LZERO;
                INT_NEG_NEG] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
  MATCH_MP_TAC LINEAR_RECURRENCE_ZERO THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:int` THEN
  USE_THEN "L" (MP_TAC o SPECL
   [`m:int`; `n:int`; `k:int`; `&0:int`; `&0:int`; `&1:int`]) THEN
  ASM_SMT_TAC[]);;

let ABELIAN_GROUP_MUL3_PAIR = prove
 (`!G (a1:A) a2 b1 b2 c1 c2.
        abelian_group G /\
        a1 IN group_carrier G /\ a2 IN group_carrier G /\
        b1 IN group_carrier G /\ b2 IN group_carrier G /\
        c1 IN group_carrier G /\ c2 IN group_carrier G
        ==> group_mul G (group_mul G a1 a2)
                        (group_mul G (group_mul G b1 b2) (group_mul G c1 c2)) =
            group_mul G (group_mul G a1 (group_mul G b1 c1))
                        (group_mul G a2 (group_mul G b2 c2))`,
  ASM_SMT_TAC[ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_MUL]);;

let ABELIAN_GROUP_INV_MUL3 = prove
 (`!G (a:A) b c.
        abelian_group G /\
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> group_inv G (group_mul G a (group_mul G b c)) =
            group_mul G (group_inv G a)
              (group_mul G (group_inv G b) (group_inv G c))`,
  ASM_SMT_TAC[GROUP_MUL; GROUP_HOMOMORPHISM_MUL;
    ABELIAN_GROUP_HOMOMORPHISM_INVERSION]);;

let ABELIAN_GROUP_ZPOW3_ADD_SUB = prove
 (`!G (x:A) y z m1 n1 k1 m2 n2 k2.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G
        ==> group_mul G (group_zpow G x (m1 + m2))
             (group_mul G (group_zpow G y (n1 + n2))
                          (group_zpow G z (k1 + k2))) =
            group_mul G
             (group_mul G (group_zpow G x m1)
               (group_mul G (group_zpow G y n1) (group_zpow G z k1)))
             (group_mul G (group_zpow G x m2)
               (group_mul G (group_zpow G y n2) (group_zpow G z k2))) /\
            group_mul G (group_zpow G x (m1 - m2))
             (group_mul G (group_zpow G y (n1 - n2))
                          (group_zpow G z (k1 - k2))) =
            group_mul G
             (group_mul G (group_zpow G x m1)
               (group_mul G (group_zpow G y n1) (group_zpow G z k1)))
             (group_inv G
               (group_mul G (group_zpow G x m2)
                 (group_mul G (group_zpow G y n2) (group_zpow G z k2))))`,
  ASM_SMT_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_SUB; group_div;
    ABELIAN_GROUP_INV_MUL3; GROUP_ZPOW; ABELIAN_GROUP_MUL3_PAIR; GROUP_INV]);;

let GROUP_ZPOW_23_ID = prove
 (`!G (v:A).
        v IN group_carrier G /\
        (group_zpow G v (&2) = v \/ group_zpow G v (&2) = group_inv G v) /\
        (group_zpow G v (&3) = v \/ group_zpow G v (&3) = group_inv G v)
        ==> v = group_id G`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!j:int. group_zpow G (v:A) j = v \/ group_zpow G v j = group_inv G v
            <=> &(group_element_order G v) divides (j - &1) \/
                &(group_element_order G v) divides (j + &1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `v:A`; `j:int`; `&1:int`] GROUP_ZPOW_EQ) THEN
    MP_TAC(ISPECL [`G:A group`; `v:A`; `j:int`; `-- &1:int`]
      GROUP_ZPOW_EQ) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_NEG] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INTEGER_RULE `!j n:int. (j == &1) (mod n) <=> n divides (j -
      &1)`; INTEGER_RULE `!j n:int. (j == -- &1) (mod n) <=> n divides (j +
      &1)`];
    ALL_TAC] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1; GSYM num_divides;
    GSYM DIVIDES_ONE] THEN
  MP_TAC(NUMBER_RULE
   `!n a. n divides a /\ n divides (a + 1) ==> n divides 1`) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degrees, and the composition law for substitutions.                       *)
(* ------------------------------------------------------------------------- *)

let ec_fdeg = define
 `ec_fdeg(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) =
        ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6)) p`;;

let ECFCOMPOSE_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6:A x y th z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!u v. (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
               ==> th(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                   ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                   (ec_fpoly(f,a1,a2,a3,a4,a6)) u x)
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                     (ec_fpoly(f,a1,a2,a3,a4,a6)) v x)
                      y)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z = th z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`;
                 `th:ecL->ecL`; `z:ecL`] FRACTION_RING_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[GSYM ec_ffield; GSYM ec_fembed] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM; FORALL_PAIR_THM;
                 EC_FSUBST]);;

let ECFCOMPOSE_IMAGE = prove
 (`!f a1 a2 a3 a4 a6:A x y th z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6) (th x,th y) z =
            th(ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve; ec_fcurve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(th:ecL->ecL) x`; `(th:ecL->ecL) y`;
                 `(th:ecL->ecL) o ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`;
                 `z:ecL`] ECFCOMPOSE_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EC_FSUBST] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ec_fcurve; EC_CURVE_MAP; ec_map; RING_HOMOMORPHISM_IN_CARRIER;
      POLY_CONST; RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FFIELD_BASICS];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RATFUN_EVAL_IN_CARRIER;
      RATFUN_EVAL_IMAGE; RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FFIELD_BASICS];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      EC_FSUBST];
    ASM_SMT_TAC[EC_COORDINATE_RING_CARRIER; RING_HOMOMORPHISM_ADD;
      RING_HOMOMORPHISM_MUL; RING_MUL; RATFUN_EVAL_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RATFUN_EVAL_IMAGE;
        EC_FFIELD_BASICS]]);;

let ECFCOMPOSE_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))
              (SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
                    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)) p
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) p) /\
            (!p. p IN ring_carrier(poly_ring f (:1)) /\
                 ~(p = ring_0(poly_ring f (:1)))
                 ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6)) p
                         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
                       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[ec_generic] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `\z:ecL. z`;
                   `p:(1->num)->A`] RATFUN_EVAL_UNIQUE) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ID; ec_fpoly; ec_X];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]]);;

let ECFCOMPOSE_ODD = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ec_fdeg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = 0)
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
            (!p. p IN ring_carrier(poly_ring f (:1)) /\
                 ~(p = ring_0(poly_ring f (:1)))
                 ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                     (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))`,
  ASM_SMT_TAC[ec_fdeg; EC_FFIELD_BASICS; EC_FCURVE_GROUP; EC_FODD_RATIONAL;
    ec_height; ec_rational; ec_fodd; IN; RATFUN_EVAL_NONZERO]);;

let EC_FSUBST_COMPOSE = prove
 (`!f a1 a2 a3 a4 a6:A x1 y1 x2 y2 z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ~(ec_fdeg(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) = 0) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(ec_fdeg(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) = 0) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x2,y2)
              (ec_fsubst(f,a1,a2,a3,a4,a6) (x1,y1) z) =
            ec_fsubst(f,a1,a2,a3,a4,a6)
              (ec_fsubst(f,a1,a2,a3,a4,a6) (x2,y2) x1,
               ec_fsubst(f,a1,a2,a3,a4,a6) (x2,y2) y1) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:ecL`; `y1:ecL`] ECFCOMPOSE_ODD) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[ECFCOMPOSE_IMAGE; POLY_CONST; RATFUN_EVAL_CONST;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FSUBST; ECFCOMPOSE_ODD]);;

let EC_FSUBST_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
               ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ECFCOMPOSE_UNIQUE THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ECFCOMPOSE_GENERIC] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
    QUADRATIC_RING_DECOMPOSE) THEN
  ASM_SMT_TAC[ec_coordinate_ring; EC_LINEAR_CUBIC; POLY_RING_CLAUSES; ec_fpoly;
    ec_Y; RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_MUL; RING_MUL; EC_COORDINATE_RING_CARRIER;
    POLY_0_1_IN_RING; ECFCOMPOSE_GENERIC]);;

(* ------------------------------------------------------------------------- *)
(* Composition of points: p o q is the substitution of q into p.             *)
(* ------------------------------------------------------------------------- *)

let ec_fcomp = define
 `(ec_fcomp(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) NONE =
        NONE) /\
  (ec_fcomp(f,a1,a2,a3,a4,a6) p (SOME(x,y)) =
        ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) p)`;;

let ec_ftrace = define
 `ec_ftrace(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) =
        (&(ec_fdeg(f,a1,a2,a3,a4,a6)
            (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p
                       (ec_generic(f,a1,a2,a3,a4,a6)))) -
         &(ec_fdeg(f,a1,a2,a3,a4,a6) p)) - &1:int`;;

let EC_FCOMP_NONE = prove
 (`!f a1 a2 a3 a4 a6:A q.
        ec_fcomp(f,a1,a2,a3,a4,a6) NONE q = NONE`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fcomp; ec_map]);;

let EC_FCOMP_ID = prove
 (`!f a1 a2 a3 a4 a6:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) q =
            group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6) q
              (group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) =
            group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[EC_FCURVE_GROUP; EC_FCOMP_NONE; ec_fcomp]);;

let EC_FDEG_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_fdeg(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) = 1`,
  ASM_SMT_TAC[EC_FFIELD_BASICS; ec_fdeg; ec_generic; ec_height; ec_fpoly; ec_X;
    RATFUN_HEIGHT_POLY; POLY_VAR_UNIV; POLY_DEG_VAR; FIELD_NONTRIVIAL]);;

let EC_FDEG_GENERIC_ZPOW = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (ec_generic(f,a1,a2,a3,a4,a6)) n)):int =
            n pow 2 /\
            ec_ftrace(f,a1,a2,a3,a4,a6)
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                          (ec_generic(f,a1,a2,a3,a4,a6)) n) = &2 * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) /\
    ec_generic(f,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
    group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCURVE_GROUP; ec_fodd; EC_FODD_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &(ec_fdeg(f,a1,a2,a3,a4,a6)
           (group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                       (ec_generic(f,a1,a2,a3,a4,a6)) n)):int = n pow 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `\m n:int. &(ec_fdeg(f,a1,a2,a3,a4,a6)
                  (group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) m)):int`
     QUADRATIC_FORM_PARALLELOGRAM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_SUB; group_div; ec_fdeg;
       EC_FODD_PARALLELOGRAM; EC_FODD_SUBGROUP];
      DISCH_THEN(fun th -> GEN_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [SPECL [`n:int`; `&0:int`] th])] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_0; EC_FDEG_GENERIC] THEN
    REWRITE_TAC[ec_fdeg; ec_height] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[ec_ftrace; GROUP_ZPOW_ADD; GROUP_ZPOW_1]);;

let EC_FCOMP_ODD = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p /\
        (q = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0))
        ==> ec_fodd(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p q) /\
            ec_fdeg(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p q) =
            ec_fdeg(f,a1,a2,a3,a4,a6) p * ec_fdeg(f,a1,a2,a3,a4,a6) q`,
  ASM_SMT_TAC[ec_fcomp; ec_fdeg; ec_height; EC_FODD_SUBGROUP;
    EC_FCURVE_GROUP; EC_HEIGHT_POS; EC_FODD_SUBST]);;

let EC_FCOMP_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (q = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0))
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (\p. ec_fcomp(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ec_fcomp] THEN
    MP_TAC(SPEC_ALL EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      ((=) `NONE:(ecL#ecL)option` o rand o concl)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `q:(ecL#ecL)option`]
    EC_HEIGHT_POS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_fdeg]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[EC_FODD_SUBST; ARITH_RULE `1 <= n <=> ~(n = 0)`; ec_fcomp;
    ETA_AX]);;

let EC_FCOMP_LEFT = prove
 (`!f a1 a2 a3 a4 a6:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (q = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0))
        ==> (!x y. x IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
                   y IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    x y) q =
                       group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_fcomp(f,a1,a2,a3,a4,a6) x q)
                         (ec_fcomp(f,a1,a2,a3,a4,a6) y q)) /\
            (!x. x IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                       (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) x)
                       q =
                     group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                       (ec_fcomp(f,a1,a2,a3,a4,a6) x q)) /\
            (!x n. x IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     x n) q =
                       group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_fcomp(f,a1,a2,a3,a4,a6) x q) n) /\
            (!x. x IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6) x q IN
                     group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_FCOMP_GROUP) THEN
  DISCH_THEN(fun th -> SIMP_TAC[BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_MUL th);
    BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_INV th);
    BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)] THEN
    MP_TAC th) THEN
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let EC_FCOMP_ASSOC = prove
 (`!f a1 a2 a3 a4 a6:A p q r.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
        (q = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0)) /\
        (r = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) r /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) r = 0))
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p q) r =
            ec_fcomp(f,a1,a2,a3,a4,a6) p (ec_fcomp(f,a1,a2,a3,a4,a6) q r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(ASM_REWRITE_TAC[ec_fcomp; EC_FCOMP_NONE] THEN NO_TAC) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; t] EC_HEIGHT_POS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_fdeg]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; LEFT_IMP_EXISTS_THM])
   [`r:(ecL#ecL)option`; `q:(ecL#ecL)option`] THEN
  MAP_EVERY X_GEN_TAC [`x1:ecL`; `y1:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY X_GEN_TAC [`x2:ecL`; `y2:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[ec_fcomp; ec_map; EC_MAP_COMPOSE] THEN
  MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
  MAP_EVERY EXISTS_TAC
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`] THEN
  ASM_SMT_TAC[o_THM; EC_FSUBST_COMPOSE; ec_fdeg; EC_FCURVE_GROUP; ec_fcurve;
    IN]);;

let EC_FCOMP_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (!p. p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                       (ec_generic(f,a1,a2,a3,a4,a6)) = p) /\
            (!q. q = NONE \/
                 ec_fodd(f,a1,a2,a3,a4,a6) q /\
                 ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0)
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                       (ec_generic(f,a1,a2,a3,a4,a6)) q = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `p:(ecL#ecL)option` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ec_map (\z:ecL. z) p` THEN CONJ_TAC THENL
     [REWRITE_TAC[ec_generic; ec_fcomp] THEN MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
      MAP_EVERY EXISTS_TAC
       [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
        `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
        `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
        `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
        `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
        `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`] THEN
      ASM_SMT_TAC[EC_FSUBST_GENERIC; EC_FCURVE_GROUP; ec_fcurve; IN];
      SPEC_TAC(`p:(ecL#ecL)option`,`p:(ecL#ecL)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map]];
    ASM_SMT_TAC[ec_fcomp; EC_HEIGHT_POS; ec_fdeg; EC_FODD_SUBST]]);;

let EC_FDEG_INV = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p) =
            ec_fdeg(f,a1,a2,a3,a4,a6) p`,
  ASM_SIMP_TAC[EC_FCURVE_GROUP; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fcurve;
    ec_neg; ec_fdeg; ec_height]);;

let EC_FDEG_SQUARE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p p) =
            4 * ec_fdeg(f,a1,a2,a3,a4,a6) p`,
  ASM_SMT_TAC[EC_FODD_PARALLELOGRAM; ec_fodd; GROUP_MUL_RINV; EC_FCURVE_GROUP;
    ec_fdeg; ec_height]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms: odd points such that composition with them is additive.    *)
(* ------------------------------------------------------------------------- *)

let ec_fendo = define
 `ec_fendo(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) <=>
        ec_fodd(f,a1,a2,a3,a4,a6) p /\
        !q r. ec_fodd(f,a1,a2,a3,a4,a6) q /\ ec_fodd(f,a1,a2,a3,a4,a6) r /\
              ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0) /\
              ~(ec_fdeg(f,a1,a2,a3,a4,a6) r = 0) /\
              ~(ec_fdeg(f,a1,a2,a3,a4,a6)
                  (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q r) = 0)
              ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                    (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q r) =
                  group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_fcomp(f,a1,a2,a3,a4,a6) p q)
                    (ec_fcomp(f,a1,a2,a3,a4,a6) p r)`;;

let EC_FENDO_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fendo(f,a1,a2,a3,a4,a6)
              (group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) /\
            ec_fendo(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) /\
            (!p q. ec_fendo(f,a1,a2,a3,a4,a6) p /\
                   ec_fendo(f,a1,a2,a3,a4,a6) q
                   ==> ec_fendo(f,a1,a2,a3,a4,a6)
                        (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                   p q)) /\
            (!p. ec_fendo(f,a1,a2,a3,a4,a6) p
                 ==> ec_fendo(f,a1,a2,a3,a4,a6)
                 (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p)) /\
            (!p n. ec_fendo(f,a1,a2,a3,a4,a6) p
                   ==> ec_fendo(f,a1,a2,a3,a4,a6)
                        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    p n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FCURVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_fodd(f,a1,a2,a3,a4,a6) p
        ==> p IN group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL [SIMP_TAC[ec_fodd]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[ec_fendo] THENL
   [ASM_SIMP_TAC[EC_FCOMP_ID; GROUP_MUL_LID];
    ASM_SMT_TAC[EC_FCOMP_GENERIC];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN ASM_SIMP_TAC[] THEN
   MAP_EVERY X_GEN_TAC [`u:(ecL#ecL)option`; `v:(ecL#ecL)option`] THEN
   STRIP_TAC THEN
   (SUBGOAL_THEN
     `ec_fodd(f,a1,a2,a3,a4,a6)
        (group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) u v)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
   MAP_EVERY (fun t ->
     MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
       EC_FCOMP_LEFT) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC)
    [`u:(ecL#ecL)option`; `v:(ecL#ecL)option`;
     `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) u v`] THEN
   ASM_SIMP_TAC[] THEN FIRST
    [MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[] THEN NO_TAC;
     MATCH_MP_TAC ABELIAN_GROUP_MUL_ZPOW THEN ASM_SIMP_TAC[] THEN NO_TAC;
     ASM_SIMP_TAC[GROUP_INV_MUL] THEN
     FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
     ASM_SIMP_TAC[GROUP_INV]]));;

let EC_FENDO_FCOMP_GENERIC_POW = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> !n. ec_fcomp(f,a1,a2,a3,a4,a6) p
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) (&n)) =
                group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add") o
    GEN_REWRITE_RULE I [ec_fendo]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_0; EC_FCOMP_ID];
      POP_ASSUM(LABEL_TAC "ih")] THEN
  ASM_SMT_TAC[GROUP_ZPOW_1; INT_OF_NUM_SUC; GROUP_ZPOW_ADD; EXP_EQ_0;
    ec_fodd; EC_FCOMP_GENERIC; EC_FODD_SUBGROUP; INT_OF_NUM_POW;
      EC_FDEG_GENERIC_ZPOW]);;

let EC_FENDO_DEG = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> (ec_fdeg(f,a1,a2,a3,a4,a6) p = 0 <=>
             p = group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    ASM_SMT_TAC[EC_FCURVE_GROUP; ec_fdeg; ec_height]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_fendo]) THEN
  MATCH_MP_TAC GROUP_ZPOW_23_ID THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ec_fodd]; ALL_TAC] THEN
  ASM_SMT_TAC[EC_FENDO_FCOMP_GENERIC_POW; EC_FDEG_GENERIC_ZPOW; ec_fdeg;
    EC_HEIGHT_POS; ec_fcomp; EC_FODD_FIXED;
    EC_FODD_SUBST_RING; EC_FODD_SUBGROUP]);;

let EC_FENDO_ADMISSIBLE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> p = NONE \/
            ec_fodd(f,a1,a2,a3,a4,a6) p /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) p = 0)`,
  ASM_SMT_TAC[EC_FENDO_DEG; EC_FCURVE_GROUP; ec_fendo]);;

let EC_FENDO_CARRIER = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6) p q IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[ec_fendo; ec_fodd; EC_FCOMP_ODD; EC_FENDO_ADMISSIBLE]);;

let EC_FENDO_FCOMP_INV = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
              (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q) =
            group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_fcomp(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `q = group_id(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  THENL [ASM_SIMP_TAC[GROUP_INV_ID; EC_FCOMP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ec_fendo(f,a1,a2,a3,a4,a6) x
        ==> x IN group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6) p x IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FENDO_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ec_fendo] o
    check ((=) `p:(ecL#ecL)option` o rand o concl)) THEN
  DISCH_THEN(fun add ->
    MP_TAC(SPECL
     [`group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q q`;
      `group_inv (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q`] add) THEN
    MP_TAC(SPECL [`q:(ecL#ecL)option`; `q:(ecL#ecL)option`] add)) THEN
  SUBGOAL_THEN
   `ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0) /\
    group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q q)
      (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q) = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID; ec_fendo;
      EC_FENDO_DEG; EC_FENDO_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ec_fodd(f,a1,a2,a3,a4,a6)
      (group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q q) /\
    ec_fodd(f,a1,a2,a3,a4,a6)
      (group_inv (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q) /\
    ~(ec_fdeg(f,a1,a2,a3,a4,a6)
       (group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q q) = 0) /\
    ~(ec_fdeg(f,a1,a2,a3,a4,a6)
       (group_inv (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q) = 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[EC_FODD_SUBGROUP; EC_FDEG_SQUARE; EC_FDEG_INV; MULT_EQ_0;
     ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[GROUP_LINV_UNIQUE; GROUP_MUL_LCANCEL; GROUP_MUL; GROUP_MUL_RID;
    GROUP_MUL_ASSOC; EC_FENDO_GROUP]);;

let EC_FENDO_FCOMP_HOM = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> (!q r. ec_fendo(f,a1,a2,a3,a4,a6) q /\
                   ec_fendo(f,a1,a2,a3,a4,a6) r
                   ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    q r) =
                       group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_fcomp(f,a1,a2,a3,a4,a6) p q)
                         (ec_fcomp(f,a1,a2,a3,a4,a6) p r)) /\
            (!q. ec_fendo(f,a1,a2,a3,a4,a6) q
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                       (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q) =
                     group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                       (ec_fcomp(f,a1,a2,a3,a4,a6) p q)) /\
            (!q n. ec_fendo(f,a1,a2,a3,a4,a6) q
                   ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     q n) =
                       group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_fcomp(f,a1,a2,a3,a4,a6) p q) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. ec_fendo(f,a1,a2,a3,a4,a6) x
        ==> x IN group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6) p x IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FENDO_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[EC_FCOMP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_LINV_UNIQUE;
     GROUP_MUL_RINV; ec_fendo; EC_FENDO_DEG; EC_FENDO_FCOMP_INV;
     EC_FENDO_GROUP];
    DISCH_TAC THEN ASM_SIMP_TAC[EC_FENDO_FCOMP_INV]] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. ec_fcomp(f,a1,a2,a3,a4,a6) p
          (group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) q (&m)) =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (ec_fcomp(f,a1,a2,a3,a4,a6) p q) (&m)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[GROUP_ZPOW_0; EC_FCOMP_ID; INT_OF_NUM_SUC;
     GROUP_ZPOW_ADD; GROUP_ZPOW_1; EC_FENDO_GROUP];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
  THEN ASM_SIMP_TAC[GROUP_ZPOW_NEG; EC_FENDO_FCOMP_INV; EC_FENDO_GROUP]);;

let EC_FENDO_FCOMP = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> ec_fendo(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `q = group_id(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  THENL [ASM_SIMP_TAC[EC_FCOMP_ID; EC_FENDO_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "addp") o
    GEN_REWRITE_RULE I [ec_fendo] o
    check ((=) `p:(ecL#ecL)option` o rand o concl)) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "addq") o
    GEN_REWRITE_RULE I [ec_fendo] o
    check ((=) `q:(ecL#ecL)option` o rand o concl)) THEN
  SUBGOAL_THEN
   `!x. ec_fodd(f,a1,a2,a3,a4,a6) x /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) x = 0)
        ==> ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_fcomp(f:A ring,a1,a2,a3,a4,a6) q x) /\
            ec_fdeg(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) q x) =
            ec_fdeg(f,a1,a2,a3,a4,a6) q * ec_fdeg(f,a1,a2,a3,a4,a6) x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCOMP_ODD];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fendo] THEN ASM_SMT_TAC[EC_FCOMP_ODD; EC_FCOMP_ASSOC;
    MULT_EQ_0; ec_fodd; EC_FENDO_DEG; EC_FODD_SUBGROUP]);;

let EC_FENDO_DEG_FORM = prove
 (`!f a1 a2 a3 a4 a6:A p m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p m)
                 (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                             (ec_generic(f,a1,a2,a3,a4,a6)) n))):int =
            &(ec_fdeg(f,a1,a2,a3,a4,a6) p) * m pow 2 +
            ec_ftrace(f,a1,a2,a3,a4,a6) p * m * n + n pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fendo]) THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) /\
    (p:(ecL#ecL)option) IN
    group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) /\
    ec_generic(f,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCURVE_GROUP; ec_fodd; EC_FODD_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\m n. &(ec_fdeg(f,a1,a2,a3,a4,a6)
             (group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
               (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p m)
               (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (ec_generic(f,a1,a2,a3,a4,a6)) n))):int`
   QUADRATIC_FORM_PARALLELOGRAM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ;
      ABELIAN_GROUP_ZPOW2_ADD_SUB] THEN
    ASM_SMT_TAC[ec_fdeg; EC_FODD_PARALLELOGRAM; EC_FODD_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SPECL [`m:int`; `n:int`])] THEN
  ASM_SMT_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_MUL_RID;
    EC_FDEG_GENERIC; ec_ftrace]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic equation alpha^2 - t alpha + d = 0.                    *)
(* ------------------------------------------------------------------------- *)

let ec_fcomb3 = define
 `ec_fcomb3(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) m n k =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_fcomp(f,a1,a2,a3,a4,a6) p p) m)
         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p n)
           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6)) k))`;;

let EC_FCOMB3_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> abelian_group(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6) p p IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_fendo(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p p) /\
            (!m n k. ec_fendo(f,a1,a2,a3,a4,a6)
                       (ec_fcomb3(f,a1,a2,a3,a4,a6) p m n k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FENDO_GROUP) THEN
  ASM_SIMP_TAC[EC_FENDO_FCOMP; ec_fcomb3; EC_FENDO_CARRIER; EC_FCURVE_GROUP]);;

let EC_FCOMB3_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p m1 n1 k1 m2 n2 k2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p m1 n1 k1)
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p m2 n2 k2) =
            ec_fcomb3(f,a1,a2,a3,a4,a6) p (m1 + m2) (n1 + n2) (k1 + k2) /\
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p m1 n1 k1)
              (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (ec_fcomb3(f,a1,a2,a3,a4,a6) p m2 n2 k2)) =
            ec_fcomb3(f,a1,a2,a3,a4,a6) p (m1 - m2) (n1 - n2) (k1 - k2)`,
  ASM_SIMP_TAC[EC_FCOMB3_BASICS; ec_fcomb3; ABELIAN_GROUP_ZPOW3_ADD_SUB]);;

let EC_FCOMB3_PARALLELOGRAM = prove
 (`!f a1 a2 a3 a4 a6:A p m1 n1 k1 m2 n2 k2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p (m1 + m2) (n1 + n2) (k1 + k2)) +
            ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p (m1 - m2) (n1 - n2) (k1 - k2)) =
            2 * ec_fdeg(f,a1,a2,a3,a4,a6)
                  (ec_fcomb3(f,a1,a2,a3,a4,a6) p m1 n1 k1) +
            2 * ec_fdeg(f,a1,a2,a3,a4,a6)
                  (ec_fcomb3(f,a1,a2,a3,a4,a6) p m2 n2 k2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FCOMB3_BASICS) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP EC_FCOMB3_MUL th)]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN ASM_SIMP_TAC[ec_fdeg;
    EC_FODD_PARALLELOGRAM; ec_fendo]);;

let EC_FCOMB3_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A p n k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) n k =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p n)
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6)) k) /\
            ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (&0) (&0) =
            ec_fcomp(f,a1,a2,a3,a4,a6) p p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FCOMB3_BASICS) THEN
  ASM_SIMP_TAC[ec_fcomb3; GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID;
               GROUP_MUL_RID; GROUP_MUL; GROUP_ZPOW; GROUP_ID]);;

let EC_FCOMB3_FCOMP = prove
 (`!f a1 a2 a3 a4 a6:A p n k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) n k) =
            ec_fcomb3(f,a1,a2,a3,a4,a6) p n k (&0)`,
  ASM_SIMP_TAC[EC_FCOMB3_BASICS; EC_FCOMB3_ZERO; EC_FENDO_GROUP;
    EC_FENDO_FCOMP_HOM; EC_FCOMP_GENERIC; ec_fcomb3; GROUP_ZPOW_0;
    GROUP_MUL_RID]);;

let EC_FCOMB3_DIFF = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) (&1) (&1))
              (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) (&1) (-- &1)) =
            ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (&0) (-- &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FCOMB3_BASICS) THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL [`&1:int`; `-- &1:int`]
    (MATCH_MP EC_FCOMB3_FCOMP th))) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `r = ec_fcomb3(f:A ring,a1,a2,a3,a4,a6) p (&0) (&1) (-- &1)` THEN
  SUBGOAL_THEN
   `r = NONE \/
    ec_fodd(f,a1,a2,a3,a4,a6) r /\ ~(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) r = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FENDO_ADMISSIBLE];
    ALL_TAC] THEN
  ASM_SMT_TAC[EC_FCOMP_LEFT; EC_FCOMP_GENERIC; EC_FCOMB3_ZERO; GROUP_ZPOW_1;
    EC_FCOMB3_MUL; INT_ADD_LID]);;

let EC_FCOMB3_GRAM = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (&0) (&0))):int =
            &(ec_fdeg(f,a1,a2,a3,a4,a6) p) pow 2 /\
            &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) (&1) (&0))):int =
            &(ec_fdeg(f,a1,a2,a3,a4,a6) p) /\
            &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) (&0) (&1))):int = &1 /\
            &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&0) (&1) (&1))):int =
            &(ec_fdeg(f,a1,a2,a3,a4,a6) p) +
            ec_ftrace(f,a1,a2,a3,a4,a6) p + &1 /\
            &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (&1) (&0))):int =
            &(ec_fdeg(f,a1,a2,a3,a4,a6) p) *
            (&(ec_fdeg(f,a1,a2,a3,a4,a6) p) +
             ec_ftrace(f,a1,a2,a3,a4,a6) p + &1) /\
            &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (&0) (&1))):int =
            &2 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p) pow 2 + &2 -
            (&(ec_fdeg(f,a1,a2,a3,a4,a6) p) +
             ec_ftrace(f,a1,a2,a3,a4,a6) p + &1) *
            (&(ec_fdeg(f,a1,a2,a3,a4,a6) p) -
             ec_ftrace(f,a1,a2,a3,a4,a6) p + &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FCOMB3_BASICS) THEN
  SUBGOAL_THEN
   `!x q. ec_fendo(f,a1,a2,a3,a4,a6) x /\ ec_fendo(f,a1,a2,a3,a4,a6) q
          ==> ec_fdeg(f:A ring,a1,a2,a3,a4,a6)
                (ec_fcomp(f,a1,a2,a3,a4,a6) x q) =
              ec_fdeg(f,a1,a2,a3,a4,a6) x * ec_fdeg(f,a1,a2,a3,a4,a6) q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCOMP_ODD; EC_FENDO_ADMISSIBLE; ec_fendo];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(ecL#ecL)option`; `&1:int`; `&0:int`; `&0:int`;
                 `&0:int`; `&0:int`; `&1:int`] EC_FCOMB3_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_SUB_RZERO; INT_SUB_LZERO;
                  INT_NEG_0] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP EC_FCOMB3_DIFF th)]) THEN
  FIRST_ASSUM(let tm = `&1:int` in fun th -> REWRITE_TAC[GSYM(SPECL [tm; tm]
    (MATCH_MP EC_FCOMB3_FCOMP th))]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(SPEC_ALL(MATCH_MP EC_FCOMB3_ZERO th))]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT1(SPEC_ALL(MATCH_MP EC_FCOMB3_ZERO th))]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EC_FENDO_DEG_FORM th]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EC_FENDO_DEG_FORM th]) THEN
  CONV_TAC INT_RING);;

let EC_FENDO_CHAR_EQ = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) p p =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p
                         (ec_ftrace(f,a1,a2,a3,a4,a6) p))
             (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_generic(f,a1,a2,a3,a4,a6))
                         (--(&(ec_fdeg(f,a1,a2,a3,a4,a6) p))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FCOMB3_BASICS) THEN
  SUBGOAL_THEN
   `ec_fcomb3(f,a1,a2,a3,a4,a6) p (&1) (--(ec_ftrace(f,a1,a2,a3,a4,a6) p))
      (&(ec_fdeg(f,a1,a2,a3,a4,a6) p)) =
    group_id(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM EC_FENDO_DEG; GSYM INT_OF_NUM_EQ] THEN
    MP_TAC(ISPEC
     `\m n k. &(ec_fdeg(f,a1,a2,a3,a4,a6)
                 (ec_fcomb3(f:A ring,a1,a2,a3,a4,a6) p m n k)):int`
     QUADRATIC_FORM_PARALLELOGRAM_3) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[INT_OF_NUM_EQ;
       EC_FCOMB3_PARALLELOGRAM];
      DISCH_THEN(MP_TAC o SPECL
       [`&1:int`; `--(ec_ftrace(f:A ring,a1,a2,a3,a4,a6) p)`;
        `&(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) p):int`])] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EC_FCOMB3_GRAM th]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL
    (MATCH_MP EC_FCOMB3_ZERO th)))]) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(ecL#ecL)option`;
    `&1:int`; `--(ec_ftrace(f:A ring,a1,a2,a3,a4,a6) p)`;
    `&(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) p):int`;
    `&0:int`; `ec_ftrace(f:A ring,a1,a2,a3,a4,a6) p`;
    `--(&(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) p)):int`] EC_FCOMB3_MUL) THEN
  ASM_SMT_TAC[EC_FCOMB3_ZERO; GROUP_MUL_LID; GROUP_MUL; GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* No zero divisors among the endomorphisms, and the bound t^2 <= 4 d.       *)
(* ------------------------------------------------------------------------- *)

let ECFDUAL_ENDO = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_fodd(f,a1,a2,a3,a4,a6) p /\
            (p = NONE \/
             ec_fodd(f,a1,a2,a3,a4,a6) p /\
             ~(ec_fdeg(f,a1,a2,a3,a4,a6) p = 0))`,
  ASM_SMT_TAC[ec_fendo; ec_fodd; EC_FENDO_DEG; EC_FCURVE_GROUP]);;

let ECFDUAL_GROUP_CANCEL = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x (group_mul G y (group_inv G x)) = y /\
            group_mul G x (group_inv G (group_mul G x (group_inv G y))) = y`,
  ASM_SMT_TAC[GROUP_INV_MUL; GROUP_INV; abelian_group;
    GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let ECFDUAL_ABELIAN_INV_MUL = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_inv G (group_mul G x y) =
            group_mul G (group_inv G x) (group_inv G y)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; ABELIAN_GROUP_HOMOMORPHISM_INVERSION]);;

let EC_FENDO_ZPOW_EQ_ID = prove
 (`!f a1 a2 a3 a4 a6:A p n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p n =
             group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) <=>
             n = &0 \/ p = group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFDUAL_ENDO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM EC_FENDO_DEG; EC_FENDO_GROUP] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(ecL#ecL)option`; `n:int`; `&0:int`]
    EC_FENDO_DEG_FORM) THEN
  ASM_SMT_TAC[GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_ZPOW; INT_ENTIRE;
    INT_POW_EQ_0]);;

let EC_FENDO_FCOMP_EQ_ID = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> (ec_fcomp(f,a1,a2,a3,a4,a6) p q =
             group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) <=>
             p = group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) \/
             q = group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))))`,
  ASM_SMT_TAC[ECFDUAL_ENDO; EC_FENDO_FCOMP; EC_FENDO_DEG; EC_FCOMP_ODD;
    MULT_EQ_0]);;

let ECFDUAL_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> abelian_group(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ~(ec_generic(f,a1,a2,a3,a4,a6) =
              group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) /\
            ec_fdeg(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) = 1 /\
            (!m n. group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6)) m =
                   group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6)) n <=> m = n)`,
  ASM_SMT_TAC[EC_FENDO_GROUP; ECFDUAL_ENDO; EC_FCURVE_GROUP; ec_generic;
    EC_FDEG_GENERIC_ZPOW; GROUP_ZPOW_1]);;

let EC_FTRACE_BOUND = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2 <=
            &4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(ecL#ecL)option`; `&2:int`;
                 `--(ec_ftrace(f:A ring,a1,a2,a3,a4,a6) p)`]
    EC_FENDO_DEG_FORM) THEN
  ASM_SMT_TAC[]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecend_iface;;
type_invention_error := ellport_ecend_tie;;
