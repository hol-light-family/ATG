(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: simultaneous rescaling. For   *)
(* finitely many elements t i, u i j of a number field and a real function   *)
(* h on C invariant under conjugation there are maps hh n of the field,      *)
(* commuting with its automorphisms, such that hh n (t i) * u i j is an      *)
(* algebraic integer and sg(hh n (t i)) / n tends to h(sg(t i)) for every    *)
(* complex embedding sg.                                                     *)
(*                                                                           *)
(*   BEAL_CYCLIC_INTERPOLATE      interpolation on a finite set by a         *)
(*                                polynomial with real coefficients          *)
(*   BEAL_CYCLIC_ROUND_COEFF      integers a n with a n * d / n tending to x *)
(*   BEAL_CYCLIC_EXISTS_BALANCING the simultaneous rescaling                 *)
(*                                                                           *)
(* Encoding (as in Beal/beal_spectral.ml).                                   *)
(* - The number field is k:complex ring with beal_spectral_field k (a        *)
(*   number field inside C); its integers are                                *)
(*   ring_carrier(ring_of_integers k); its automorphisms are                 *)
(*   group_carrier(galois_group (subfield_generated k {},k) I); a complex    *)
(*   embedding is sg with ring_homomorphism (k,complex_ring) sg.             *)
(* - The index sets are finite sets ix, jx of natural numbers, as in the     *)
(*   first half of the bridge; a polynomial of degree less than n is         *)
(*   vsum {k | k < n} (\k. c k * z pow k).                                   *)
(* - The limits are (.. --> a) sequentially; the division by n is the        *)
(*   product with inv(Cx(&n)).                                               *)
(* - The real function on C is h and the maps of the field are hh (f is the  *)
(*   name of absolute values in the other files).                            *)
(* - BEAL_CYCLIC_EXISTS_BALANCING says that the products hh n (t i) * u i j  *)
(*   are integers; the integers have no names of their own. That hh n is a   *)
(*   map of the field is the clause that hh n maps the carrier to itself.    *)
(*                                                                           *)
(* Inputs: Beal/beal_spectral.ml and Beal/beal_spectral_support_field.ml     *)
(* (the field, its automorphisms).                                           *)
(* Used in Beal/beal_cyclic_bridge_frame.ml                                  *)
(* (BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED).                                     *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_INTERPOLATE: the interpolation is in Newton's form, by      *)
(*   induction on the finite set (BEAL_CYCLIC_BRIDGE_INTERPOLATE_COMPLEX:    *)
(*   g a + (z - a) p(z) with p interpolating the divided difference on the   *)
(*   rest; _SHIFT: such an expression is again a polynomial); then the       *)
(*   passage to real coefficients.                                           *)
(* - BEAL_CYCLIC_BRIDGE_INTERPOLATE_DENOM (a common denominator of finitely  *)
(*   many elements of the field, the form that BEAL_CYCLIC_EXISTS_BALANCING  *)
(*   uses): NUMBER_FIELD_INTEGRAL_MULTIPLE (ANT/numfield.ml) for one element *)
(*   and an induction over a finite set of elements.                         *)
(* - BEAL_CYCLIC_ROUND_COEFF: the comparison of a n d / n - x with |d| / n   *)
(*   (REALLIM_NULL_COMPARISON).                                              *)
(* - BEAL_CYCLIC_EXISTS_BALANCING: the nodes are the values g (t i) for g    *)
(*   in complex_embeddings k (a finite set; every homomorphism agrees on k   *)
(*   with one of them: COMPLEX_EMBEDDINGS_RESTRICTION); the common           *)
(*   denominator is that of the finite set of the products                   *)
(*   t i ^ l * u i j; the finite sums are treated by                         *)
(*   BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_IN and _HOM_VSUM.                   *)
(* Further lemmas: BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_LT (sums over         *)
(* {k | k < n}, one step).                                                   *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_spectral_support_field.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* Sums over {k | k < n}, one step at a time *)
let BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_LT = prove
 (`(!(f:num->complex). vsum {k:num | k < 0} f = Cx(&0)) /\
   (!(f:num->complex) (n:num).
        vsum {k:num | k < SUC n} f = vsum {k:num | k < n} f + f n)`,
  CONJ_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `{k:num | k < SUC n} = n INSERT {k:num | k < n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    MATCH_ACCEPT_TAC COMPLEX_ADD_SYM]);;

(* b + (z - a) p(z) is a polynomial when p is one *)
let BEAL_CYCLIC_BRIDGE_INTERPOLATE_SHIFT = prove
 (`!(n:num) (c:num->complex) (a:complex) (b:complex).
        ?c':num->complex.
            !z. vsum {k:num | k < SUC n} (\k. c' k * z pow k) =
                b + (z - a) * vsum {k:num | k < n} (\k. c k * z pow k)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `\k:num. (b:complex)` THEN
    REWRITE_TAC[BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_LT; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`c:num->complex`; `a:complex`; `b:complex`]) THEN
  REWRITE_TAC[BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:num->complex`) THEN
  EXISTS_TAC
   `\k:num. if k = SUC n then (c:num->complex) n
            else if k = n then c1 n - a * c n else c1 k` THEN
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[ARITH_RULE `~(n = SUC n)`] THEN
  SUBGOAL_THEN
   `vsum {k:num | k < n}
         (\k. (if k = SUC n then (c:num->complex) n
               else if k = n then c1 n - a * c n else c1 k) * z pow k) =
    vsum {k:num | k < n} (\k. c1 k * z pow k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING);;

(* Every complex function agrees on a finite set with a polynomial           *)
(* (Newton's form: g a + (z - a) p(z), p interpolating the divided           *)
(* difference on the rest)                                                   *)
let BEAL_CYCLIC_BRIDGE_INTERPOLATE_COMPLEX = prove
 (`!(t:complex->bool).
        FINITE t
        ==> !(g:complex->complex).
                ?(n:num) (c:num->complex).
                    !z. z IN t
                        ==> vsum {k:num | k < n} (\k. c k * z pow k) = g z`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `t:complex->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `g:complex->complex` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\z:complex. (g z - g a) / (z - a)`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `a:complex`;
                `(g:complex->complex) a`]
    BEAL_CYCLIC_BRIDGE_INTERPOLATE_SHIFT) THEN
  DISCH_THEN(X_CHOOSE_TAC `c':num->complex`) THEN
  MAP_EVERY EXISTS_TAC [`SUC n`; `c':num->complex`] THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `z:complex` THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(z:complex = a)` MP_TAC THENL
     [ASM_SMT_TAC[]; CONV_TAC COMPLEX_FIELD]]);;

(* A real function on C invariant under conjugation agrees on a finite set   *)
(* with a polynomial with real coefficients                                  *)
let BEAL_CYCLIC_INTERPOLATE = prove
 (`!(h:complex->real) (zz:complex->bool).
        (!z. h(cnj z) = h z) /\ FINITE zz
        ==> ?(n:num) (c:num->real).
                !z. z IN zz
                    ==> vsum {k:num | k < n} (\k. Cx(c k) * z pow k) =
                        Cx(h z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `zz UNION IMAGE cnj zz`
    BEAL_CYCLIC_BRIDGE_INTERPOLATE_COMPLEX) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `\z:complex. Cx(h z)`) THEN
  REWRITE_TAC[IN_UNION; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `b:num->complex`] THEN
  DISCH_THEN(LABEL_TAC "int") THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `\k:num. Re(b k)`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "int" (MP_TAC o SPEC `z:complex`) THEN
  REMOVE_THEN "int" (MP_TAC o SPEC `cnj z`) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_POW; CNJ_CNJ; CNJ_CX] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `vsum {k:num | k < n} (\k. Cx(Re(b k)) * z pow k) =
    (vsum {k:num | k < n} (\k. b k * z pow k) +
     vsum {k:num | k < n} (\k. cnj(b k) * z pow k)) / Cx(&2)`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT; complex_div;
             GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `(b:num->complex) j` (CONJUNCT1 COMPLEX_ADD_CNJ)) THEN
    REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* A common denominator for a finite set of elements of k (the form that     *)
(* BEAL_CYCLIC_EXISTS_BALANCING uses): NUMBER_FIELD_INTEGRAL_MULTIPLE for    *)
(* each element                                                              *)
let BEAL_CYCLIC_BRIDGE_INTERPOLATE_DENOM = prove
 (`!(k:complex ring) (t:complex->bool).
        beal_spectral_field k /\ FINITE t /\ t SUBSET ring_carrier k
        ==> ?d:int. ~(d = &0) /\
                    !x. x IN t
                        ==> Cx(real_of_int d) * x IN
                            ring_carrier(ring_of_integers k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&1:int` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:complex ring`; `x:complex`]
    NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d1 * d2:int` THEN
  ASM_SMT_TAC[INT_ENTIRE; int_mul_th; CX_MUL;
    BEAL_SPECTRAL_FIELD_INT_CLOSED; COMPLEX_MUL_ASSOC]);;

let BEAL_CYCLIC_ROUND_COEFF = prove
 (`!(x:real) (d:int).
        ~(d = &0)
        ==> ?a:num->int.
                ((\n. inv(Cx(&n)) *
                      (Cx(real_of_int(a n)) * Cx(real_of_int d))) -->
                 Cx x) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(d:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th];
    ALL_TAC] THEN
  ABBREV_TAC `y = x / real_of_int d` THEN
  EXISTS_TAC `\n:num. int_of_real(floor(&n * y))` THEN
  SUBGOAL_THEN
   `!n:num. real_of_int(int_of_real(floor(&n * y))) = floor(&n * y)`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM int_rep; FLOOR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n:num. inv(&n) * (floor(&n * y) * real_of_int d)) ---> x)
    sequentially`
  MP_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[REALLIM_COMPLEX; o_DEF; CX_MUL; CX_INV]] THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n:num. abs(real_of_int d) * inv(&n)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `inv(&n) * (floor(&n * y) * real_of_int d) - x =
      (real_of_int d * inv(&n)) * (floor(&n * y) - &n * y)`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(real_of_int d = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_INV_EQ;
      FLOOR];
    ASM_SMT_TAC[REALLIM_LMUL; REALLIM_1_OVER_N]]);;

(* Finite sums stay in a set closed under addition (the carriers of k and    *)
(* of its integers), and a homomorphism of k commutes with them              *)
let BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_IN = prove
 (`!(c:complex->bool) (s:num->bool) (f:num->complex).
        Cx(&0) IN c /\ (!x y. x IN c /\ y IN c ==> x + y IN c) /\
        FINITE s /\ (!i. i IN s ==> f i IN c)
        ==> vsum s f IN c`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; VSUM_CLAUSES; COMPLEX_VEC_0]);;

let BEAL_CYCLIC_BRIDGE_INTERPOLATE_HOM_VSUM = prove
 (`!(k:complex ring) (g:complex->complex) (s:num->bool) (f:num->complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) g /\
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier k)
        ==> vsum s f IN ring_carrier k /\
            g(vsum s f) = vsum s (\i. g(f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* Simultaneous rescaling: equivariant scalars hh n depending only on the    *)
(* slope t i, normalizing the archimedean size while clearing denominators   *)
let BEAL_CYCLIC_EXISTS_BALANCING = prove
 (`!(k:complex ring) (ix:num->bool) (jx:num->bool) (t:num->complex)
    (u:num->num->complex) (h:complex->real).
        beal_spectral_field k /\ FINITE ix /\ FINITE jx /\
        (!i. i IN ix ==> t i IN ring_carrier k) /\
        (!i j. i IN ix /\ j IN jx ==> u i j IN ring_carrier k) /\
        (!z. h(cnj z) = h z)
        ==> ?hh:num->complex->complex.
                (!n z. z IN ring_carrier k ==> hh n z IN ring_carrier k) /\
                (!n i j. i IN ix /\ j IN jx
                         ==> hh n (t i) * u i j IN
                             ring_carrier(ring_of_integers k)) /\
                (!n z ta.
                     z IN ring_carrier k /\
                     ta IN group_carrier
                            (galois_group (subfield_generated k {},k) I)
                     ==> ta(hh n z) = hh n (ta z)) /\
                (!i sg. i IN ix /\ ring_homomorphism (k,complex_ring) sg
                        ==> ((\n. inv(Cx(&n)) * sg(hh n (t i))) -->
                             Cx(h(sg(t i)))) sequentially)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  (* BEAL_CYCLIC_INTERPOLATE at the nodes sg (t i), sg a complex embedding *)
  MP_TAC(ISPECL
   [`h:complex->real`;
    `IMAGE (\p:num#(complex->complex). (SND p) ((t:num->complex) (FST p)))
           (ix CROSS complex_embeddings (k:complex ring))`]
   BEAL_CYCLIC_INTERPOLATE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_COMPLEX_EMBEDDINGS] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `c:num->real`] THEN
  DISCH_THEN(LABEL_TAC "node") THEN
  (* a common denominator for the products t i ^ l * u i j *)
  MP_TAC(SPECL
   [`k:complex ring`;
    `IMAGE (\q:num#num#num.
              (t:num->complex) (FST q) pow (SND(SND q)) *
              (u:num->num->complex) (FST q) (FST(SND q)))
           (ix CROSS jx CROSS {l:num | l < m})`]
   BEAL_CYCLIC_BRIDGE_INTERPOLATE_DENOM) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT; SUBSET;
    FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "knum" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "kint" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "kadd" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "kmul" (el 5 (CONJUNCTS th)) THEN
    LABEL_TAC "kpow" (el 6 (CONJUNCTS th))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den"))) THEN
  (* BEAL_CYCLIC_ROUND_COEFF for every coefficient *)
  MP_TAC(GEN `l:num`
    (SPECL [`(c:num->real) l`; `d:int`] BEAL_CYCLIC_ROUND_COEFF)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->num->int` (LABEL_TAC "rnd")) THEN
  EXISTS_TAC
   `\(n:num) (z:complex).
        vsum {l:num | l < m}
             (\l. (Cx(real_of_int((a:num->num->int) l n)) *
                   Cx(real_of_int d)) * z pow l)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_INT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "onum" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "oint" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "oadd" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "omul" (el 6 (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THENL
   [(* hh n maps the field to itself *)
    ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_IN; FINITE_NUMSEG_LT];
    (* the products are integers *)
    REPEAT STRIP_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_INTERPOLATE_VSUM_IN THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((Cx(real_of_int((a:num->num->int) l n)) * Cx(real_of_int d)) *
       (t:num->complex) i pow l) * (u:num->num->complex) i j =
      Cx(real_of_int(a l n)) * (Cx(real_of_int d) * t i pow l * u i j)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    USE_THEN "omul" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    (* equivariance *)
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_SPECTRAL_GAL_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `ta:complex->complex`; `{l:num | l < m}`;
      `\l:num. (Cx(real_of_int((a:num->num->int) l n)) *
                Cx(real_of_int d)) * (z:complex) pow l`]
     BEAL_CYCLIC_BRIDGE_INTERPOLATE_HOM_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[VSUM_EQ;
      BEAL_SPECTRAL_FIELD_HOM_CLAUSES];
    (* the limits *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_RESTRICTION) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "node" (MP_TAC o SPECL [`i:num`; `g:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:complex->complex) ((t:num->complex) i) = sg (t i)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!n:num. inv(Cx(&n)) *
              (sg:complex->complex)
                (vsum {l:num | l < m}
                   (\l. (Cx(real_of_int((a:num->num->int) l n)) *
                         Cx(real_of_int d)) * (t:num->complex) i pow l)) =
              vsum {l:num | l < m}
                   (\l. (inv(Cx(&n)) *
                         Cx(real_of_int(a l n)) * Cx(real_of_int d)) *
                        sg(t i) pow l)`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:complex ring`; `sg:complex->complex`; `{l:num | l < m}`;
        `\l:num. (Cx(real_of_int((a:num->num->int) l n)) *
                  Cx(real_of_int d)) * (t:num->complex) i pow l`]
       BEAL_CYCLIC_BRIDGE_INTERPOLATE_HOM_VSUM) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(K ALL_TAC) THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
      ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_ASSOC; BEAL_SPECTRAL_FIELD_HOM_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LIM_VSUM; FINITE_NUMSEG_LT; LIM_COMPLEX_RMUL]]);;

type_invention_error := false;;
