(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: a point z whose n-th power is *)
(* close to +-1 at a prime is close to one of the n-th roots x (w^2)^i of    *)
(* +-1, with the loss wild s p.                                              *)
(*                                                                           *)
(*   beal_cyclic_shape_geom s z y        the cofactor of z - y in z^n - y^n  *)
(*   BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW   (w^2)^n = 1 for a root w of the     *)
(*                                       shape                               *)
(*   BEAL_CYCLIC_SHAPE_SUM_GEOM          the sum of the cofactors at the     *)
(*                                       x (w^2)^i, i < n, is n z^(n-1)      *)
(*   BEAL_CYCLIC_SHAPE_EXACT_TARGET      the jet of an n-th root of +-1      *)
(*   BEAL_CYCLIC_SHAPE_NEAREST           z is close to one of the roots      *)
(*                                                                           *)
(* Encoding: as Beal/beal_cyclic_jets.ml (the elements are algebraic         *)
(* numbers measured by f, beal_pabs p f; beal_jbound p f, beal_jexact p f    *)
(* contain that the element is algebraic). The sum is vsum over              *)
(* {j | j < n}; the exponent n - 1 - j is the truncated subtraction (j < n   *)
(* in the sum).                                                              *)
(* - BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW and BEAL_CYCLIC_SHAPE_SUM_GEOM are    *)
(*   identities of complex numbers; no absolute value occurs in them.        *)
(* - x, z, w have no typing hypothesis: x is algebraic because               *)
(*   x pow n = +-1, w because it is a root of the shape, and z because       *)
(*   z pow n - eps b is algebraic (it is part of beal_jbound);               *)
(*   PBEAL_M3_ALG_OF_POW gives these.                                        *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local_root.ml (and through it the shape, the     *)
(* local constants and the jet calculus).                                    *)
(* Proofs.                                                                   *)
(* - BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW, _SUM_GEOM: the case split over the   *)
(*   two shapes and COMPLEX_RING, with the sums over j < 2 and j < 3 written *)
(*   out (BEAL_CYCLIC_LOCAL_NEAREST_VSUM).                                   *)
(* - BEAL_CYCLIC_SHAPE_NEAREST: the ultrametric inequality for the sum over  *)
(*   i < n is BEAL_CYCLIC_LOCAL_NEAREST_SUP, proved for the two values of n; *)
(*   the product of the cofactor with z - y is                               *)
(*   BEAL_CYCLIC_LOCAL_NEAREST_GEOM_MUL, proved the same way. The typing (z, *)
(*   w, x and the cofactor are algebraic) is derived first: z from the exact *)
(*   valuation of z pow n (BEAL_VEXACT_OF_POW), x by PBEAL_M3_ALG_OF_POW.    *)
(* Lemmas: BEAL_CYCLIC_LOCAL_NEAREST_VSUM, _GEOM_MUL, _GEOM_ALG, _SUP.       *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_local_root.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

let BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW = prove
 (`!(s:beal_cyclic_shape) (w:complex).
        beal_cyclic_shape_root s w
        ==> (w pow 2) pow (beal_cyclic_shape_n s) = Cx(&1)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_n;
              beal_cyclic_shape_e] THEN
  CONV_TAC COMPLEX_RING);;

(* The cofactor of z - y in z^n - y^n *)
let beal_cyclic_shape_geom = new_definition
 `beal_cyclic_shape_geom (s:beal_cyclic_shape) (z:complex) (y:complex) =
        vsum {j:num | j < beal_cyclic_shape_n s}
             (\j. z pow j * y pow (beal_cyclic_shape_n s - 1 - j))`;;

(* The sums over j < 2 and j < 3 written out (n is 2 or 3) *)
let BEAL_CYCLIC_LOCAL_NEAREST_VSUM = prove
 (`(!f:num->complex. vsum {j:num | j < 2} f = f 0 + f 1) /\
   (!f:num->complex. vsum {j:num | j < 3} f = f 0 + f 1 + f 2)`,
  REWRITE_TAC[NUMSEG_LT; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  ASM_SMT_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; COMPLEX_VEC_0;
    COMPLEX_ADD_RID]);;

let BEAL_CYCLIC_SHAPE_SUM_GEOM = prove
 (`!(s:beal_cyclic_shape) (w:complex) (z:complex) (x:complex).
        beal_cyclic_shape_root s w
        ==> vsum {i:num | i < beal_cyclic_shape_n s}
                 (\i. beal_cyclic_shape_geom s z (x * (w pow 2) pow i)) =
            Cx(&(beal_cyclic_shape_n s)) * z pow (beal_cyclic_shape_n s - 1)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_geom; beal_cyclic_shape_root;
              beal_cyclic_shape_n; beal_cyclic_shape_e;
              BEAL_CYCLIC_LOCAL_NEAREST_VSUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_EXACT_TARGET = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (x:complex) (b:bool).
        beal_pabs p f /\
        x pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b
        ==> beal_jexact p f x (&0) (&0 - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `x:complex`; `&0:real`;
                 `beal_cyclic_shape_wild s p`; `&0:real`;
                 `beal_cyclic_shape_n s`] BEAL_JEXACT_OF_POW) THEN
  ASM_SIMP_TAC[REAL_SUB_REFL; BEAL_CYCLIC_SHAPE_EXACT_EPS;
               BEAL_CYCLIC_SHAPE_VAL_N] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `&0 - &0 - beal_cyclic_shape_wild s p` THEN
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_WILD_LE]);;

(* The cofactor times z - y is z^n - y^n (n is 2 or 3) *)
let BEAL_CYCLIC_LOCAL_NEAREST_GEOM_MUL = prove
 (`!(s:beal_cyclic_shape) (z:complex) (y:complex).
        beal_cyclic_shape_geom s z y * (z - y) =
        z pow (beal_cyclic_shape_n s) - y pow (beal_cyclic_shape_n s)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_geom; beal_cyclic_shape_n;
              BEAL_CYCLIC_LOCAL_NEAREST_VSUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_LOCAL_NEAREST_GEOM_ALG = prove
 (`!(s:beal_cyclic_shape) (z:complex) (y:complex).
        z IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers
        ==> beal_cyclic_shape_geom s z y IN ring_carrier algebraic_numbers`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_geom; beal_cyclic_shape_n;
              BEAL_CYCLIC_LOCAL_NEAREST_VSUM] THEN
  REPEAT STRIP_TAC THEN PBEAL_M3_ALG_TAC);;

(* The ultrametric inequality for the sum over i < n: one term is at least   *)
(* as large as the sum                                                       *)
let BEAL_CYCLIC_LOCAL_NEAREST_SUP = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (a:num->complex).
        beal_pabs p f /\ (!i. a i IN ring_carrier algebraic_numbers)
        ==> ?i. f(vsum {i:num | i < beal_cyclic_shape_n s} a) <= f(a i)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_n; BEAL_CYCLIC_LOCAL_NEAREST_VSUM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 9 o CONJUNCTS o MATCH_MP BEAL_PABS_CLAUSES) THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`(a:num->complex) 0`;
                    `(a:num->complex) 1 + a 2`] th) THEN
      MP_TAC(SPECL [`(a:num->complex) 1`; `(a:num->complex) 2`] th)) THEN
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED] THEN
    ASM_SMT_TAC[]]);;

let BEAL_CYCLIC_SHAPE_NEAREST = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (z:complex) (b:bool) (m:real).
        beal_pabs p f /\ beal_cyclic_shape_root s w /\
        x pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b /\
        beal_jbound p f (z pow (beal_cyclic_shape_n s) -
                         beal_cyclic_shape_eps b) m (m - &1) /\
        beal_cyclic_shape_wild s p < m
        ==> ?i:num. beal_jbound p f (z - x * (w pow 2) pow i)
                      (m - beal_cyclic_shape_wild s p)
                      (m - beal_cyclic_shape_wild s p - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_WILD_NONNEG) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_WILD_LE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(beal_cyclic_shape_n s = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LT_NZ; BEAL_CYCLIC_SHAPE_N_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f (beal_cyclic_shape_eps b) (&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_EXACT_EPS) THEN
    ASM_SIMP_TAC[beal_jexact];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_vbound p f (z pow (beal_cyclic_shape_n s) -
                     beal_cyclic_shape_eps b) m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jbound];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f (z pow (beal_cyclic_shape_n s)) (&0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `z pow (beal_cyclic_shape_n s) =
      beal_cyclic_shape_eps b +
      (z pow (beal_cyclic_shape_n s) - beal_cyclic_shape_eps b)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_ADD_OF_LT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f z (&0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_OF_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN ring_carrier algebraic_numbers /\
    w IN ring_carrier algebraic_numbers /\
    x IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_ALG; BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC;
      PBEAL_M3_ALG_OF_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:beal_cyclic_shape`; `p:num`; `f:complex->real`;
    `\i:num. beal_cyclic_shape_geom s z (x * (w pow 2) pow i)`]
   BEAL_CYCLIC_LOCAL_NEAREST_SUP) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_SUM_GEOM] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CYCLIC_LOCAL_NEAREST_GEOM_ALG THEN
    ASM_REWRITE_TAC[] THEN PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN
  ABBREV_TAC `y:complex = x * (w pow 2) pow i` THEN
  SUBGOAL_THEN `y IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[COMPLEX_POW_MUL] THEN
    ASM_SMT_TAC[COMPLEX_POW_POW; BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW;
      COMPLEX_POW_ONE; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JBOUND_PEEL THEN
  EXISTS_TAC `beal_cyclic_shape_n s` THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_VAL_N] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_EXACT_TARGET];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`Cx(&(beal_cyclic_shape_n s)) * z pow (beal_cyclic_shape_n s - 1)`;
    `beal_cyclic_shape_wild s p`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `f:complex->real`; `Cx(&(beal_cyclic_shape_n s))`;
      `(z:complex) pow (beal_cyclic_shape_n s - 1)`;
      `beal_cyclic_shape_wild s p`;
      `&(beal_cyclic_shape_n s - 1) * &0`] BEAL_VEXACT_MUL) THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_VAL_N; BEAL_VEXACT_POW; REAL_MUL_RZERO;
      REAL_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(w:real) + m - w = m`] THEN
  MATCH_MP_TAC BEAL_VBOUND_OF_NORM_LE THEN
  EXISTS_TAC `z pow (beal_cyclic_shape_n s) - beal_cyclic_shape_eps b` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `Cx(&(beal_cyclic_shape_n s)) * z pow (beal_cyclic_shape_n s - 1) IN
    ring_carrier algebraic_numbers /\
    z - y IN ring_carrier algebraic_numbers /\
    beal_cyclic_shape_geom s z y IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_LOCAL_NEAREST_GEOM_ALG] THEN
    CONJ_TAC THEN PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `z pow (beal_cyclic_shape_n s) - beal_cyclic_shape_eps b =
    beal_cyclic_shape_geom s z y * (z - y)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[BEAL_CYCLIC_LOCAL_NEAREST_GEOM_MUL]; ALL_TAC] THEN
  BEAL_JETS_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]);;

type_invention_error := false;;
