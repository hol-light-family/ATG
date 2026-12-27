(* ========================================================================= *)
(* Existence of sign matrices with the second and fourth moment conditions   *)
(* (a lemma of the paper), by the binary BCH construction: columns indexed   *)
(* by distinct elements x of a finite field F of order 2^b, rows by pairs    *)
(* (u,w) of F x F, entries the sign of the absolute trace of u x + w x^3,    *)
(* rows then repeated.                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement has no constant of its own: the main theorem              *)
(*   ABC_POLAR_SIGNS states it. A universe set u:B->bool stands in the       *)
(*   place of a quantification over types: the theorem quantifies over the   *)
(*   finite sets JJ SUBSET u and holds for every u, so users take u = (:B)   *)
(*   for their type. The rows are indexed by the i < n, and the sign         *)
(*   condition is stated for i < n and j IN JJ only.                         *)
(* - Internal: ABC_POLAR_SIGNS_CRITERION, stated for a finite column set S   *)
(*   and real entries with squares 1; the character abc_polar_signs_chi,     *)
(*   ABC_POLAR_SIGNS_SIDON and ABC_POLAR_SIGNS_BCH (finite fields:           *)
(*   Library/finite_fields.ml).                                              *)
(* Proof (internal definitions and lemmas of this file).                     *)
(* The criterion expands the second and fourth moments                       *)
(* (ABC_POLAR_SIGNS_STEP: the mixed terms vanish). abc_polar_signs_chi l h y *)
(* is the additive character (-1)^tr(y) of a field l with Q = 2^b elements   *)
(* over integer_mod_ring 2 (FINITE_FIELD_EXTENSION_EXISTS);                  *)
(* ABC_POLAR_SIGNS_CHI_ADD, _CHI_SUM and _CHI_MUL_SUM are its character      *)
(* sums (ALGEBRA_TRACE_FIBRE_FINITE). ABC_POLAR_SIGNS_SIDON: a+b+c+d = 0     *)
(* with a distinct from b, c, d forces a^3+b^3+c^3+d^3 <> 0.                 *)
(* ABC_POLAR_SIGNS_BCH: the rows (s,c) of l x l, entries                     *)
(* chi(s x_j + c x_j^3) for an injection x of JJ into l, satisfy the         *)
(* criterion. The theorem replicates them n / Q^2 times                      *)
(* (ABC_POLAR_MOMENTS_REPLICATE) and reindexes the rows by a bijection with  *)
(* {i | i < n} (ABC_POLAR_MOMENTS_REINDEX). ABC_POLAR_SIGNS_BCH, which uses  *)
(* the criterion, stands just before the theorem.                            *)
(* Helpers: ABC_POLAR_SIGNS_TRACE_01, ABC_POLAR_SIGNS_CHI_SQ,                *)
(* ABC_POLAR_SIGNS_CHI_ADD4.                                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_polar_repeat.ml";;
needs "Library/finite_fields.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_signs_chi = new_definition
 `abc_polar_signs_chi (l:L ring) (h:int->L) (y:L) =
        if algebra_trace(integer_mod_ring 2,l) h y = &0 then &1 else --(&1):int`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_SIGNS_STEP = prove
 (`!(II:A->bool) (TS:B->bool) (a:A->B->real) (v:B->real) (b:A->real).
        FINITE II /\ FINITE TS /\
        (!j. j IN TS ==> sum II (\i. b i * a i j) = &0)
        ==> sum II (\i. b i * sum TS (\j. a i j * v j)) = &0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum (II:A->bool) (\i. sum (TS:B->bool)
                        (\j. ((b:A->real) i * (a:A->B->real) i j) * (v:B->real) j))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; SUM_LMUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN ASM_SMT_TAC[SUM_RMUL]);;

let ABC_POLAR_SIGNS_TRACE_01 = prove
 (`!(l:L ring) (h:int->L) y.
        algebra_trace(integer_mod_ring 2,l) h y = &0 \/
        algebra_trace(integer_mod_ring 2,l) h y = &1`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:int->L`; `integer_mod_ring 2`; `l:L ring`; `y:L`]
    ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 2`; IN_ELIM_THM] THEN
  INT_ARITH_TAC);;

let ABC_POLAR_SIGNS_CHI_ADD = prove
 (`!(l:L ring) (h:int->L) y z.
        field_extension(integer_mod_ring 2,l) h /\
        y IN ring_carrier l /\ z IN ring_carrier l
        ==> abc_polar_signs_chi l h (ring_add l y z) =
            abc_polar_signs_chi l h y * abc_polar_signs_chi l h z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_polar_signs_chi; ALGEBRA_TRACE_ADD;
    FIELD_EXTENSION_IMP_HOMOMORPHISM; INTEGER_MOD_RING_CLAUSES] THEN
  ASM_SMT_TAC[ABC_POLAR_SIGNS_TRACE_01]);;

let ABC_POLAR_SIGNS_CHI_SQ = prove
 (`!(l:L ring) (h:int->L) y.
        real_of_int(abc_polar_signs_chi l h y) pow 2 = &1 /\
        abs(abc_polar_signs_chi l h y) = &1`,
  ASM_SMT_TAC[abc_polar_signs_chi]);;

let ABC_POLAR_SIGNS_CHI_SUM = prove
 (`!(l:L ring) (h:int->L).
        field_extension(integer_mod_ring 2,l) h /\ FINITE(ring_carrier l)
        ==> sum (ring_carrier l)
                (\y. real_of_int(abc_polar_signs_chi l h y)) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_signs_chi; COND_RAND; int_neg_th;
    int_of_num_th] THEN
  ASM_SIMP_TAC[SUM_CASES] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier l /\
         ~(algebra_trace(integer_mod_ring 2,l) (h:int->L) y = &0)} =
    {y | y IN ring_carrier l /\ algebra_trace(integer_mod_ring 2,l) h y = &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[ABC_POLAR_SIGNS_TRACE_01; INT_ARITH `~(&1:int = &0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:int->L`; `integer_mod_ring 2`; `l:L ring`; `&0:int`]
    ALGEBRA_TRACE_FIBRE_FINITE) THEN
  MP_TAC(ISPECL [`h:int->L`; `integer_mod_ring 2`; `l:L ring`; `&1:int`]
    ALGEBRA_TRACE_FIBRE_FINITE) THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 2`; IN_ELIM_THM] THEN
  ASM_SMT_TAC[HAS_SIZE; SUM_CONST]);;

let ABC_POLAR_SIGNS_CHI_MUL_SUM = prove
 (`!(l:L ring) (h:int->L) c.
        field_extension(integer_mod_ring 2,l) h /\ FINITE(ring_carrier l) /\
        c IN ring_carrier l
        ==> sum (ring_carrier l)
                (\y. real_of_int(abc_polar_signs_chi l h (ring_mul l y c))) =
            if c = ring_0 l then &(CARD(ring_carrier l)) else &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    REWRITE_TAC[abc_polar_signs_chi] THEN
    MP_TAC(ISPECL [`h:int->L`; `integer_mod_ring 2`; `l:L ring`]
      ALGEBRA_TRACE_0) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_MOD_RING_CLAUSES] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[SUM_CONST; int_of_num_th; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y'. y IN ring_carrier l /\ y' IN ring_carrier l /\
           ring_mul l y c = ring_mul l y' (c:L) ==> y = y'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    EXISTS_TAC `l:L ring` THEN EXISTS_TAC `c:L` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\y. ring_mul l y c) (ring_carrier l) = ring_carrier (l:L ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; o_DEF; ABC_POLAR_SIGNS_CHI_SUM]);;

let ABC_POLAR_SIGNS_SIDON = prove
 (`!(l:L ring) (h:int->L) a b c d.
        field_extension(integer_mod_ring 2,l) h /\
        a IN ring_carrier l /\ b IN ring_carrier l /\
        c IN ring_carrier l /\ d IN ring_carrier l /\
        ~(a = b) /\ ~(a = c) /\ ~(a = d) /\
        ring_add l (ring_add l (ring_add l a b) c) d = ring_0 l
        ==> ~(ring_add l (ring_add l (ring_add l (ring_pow l a 3)
                (ring_pow l b 3)) (ring_pow l c 3)) (ring_pow l d 3) =
              ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_char (l:L ring) = 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (l:L ring) 2 = ring_0 l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:L. x IN ring_carrier l ==> ring_neg l x = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_ADD_EQ_0] THEN
    MP_TAC(ISPECL [`l:L ring`; `x:L`]
      (RING_RULE `!r x:R. ring_add r x x = ring_mul r (ring_of_num r 2) x`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `d = ring_neg l (ring_add l (ring_add l a b) (c:L))`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_ADD_EQ_0; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `a:L`; `b:L`; `c:L`; `d:L`]
   (RING_RULE
     `!r a b c d:R.
        d = ring_neg r (ring_add r (ring_add r a b) c)
        ==> ring_add r (ring_add r (ring_add r (ring_pow r a 3)
              (ring_pow r b 3)) (ring_pow r c 3)) (ring_pow r d 3) =
            ring_mul r (ring_of_num r 3)
              (ring_mul r (ring_mul r (ring_add r a b) (ring_add r a c))
                 (ring_add r a d))`)) THEN
  ASM_SMT_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1; RING_ADD_LZERO; RING_1; RING_MUL; RING_ADD;
    RING_MUL_LID; FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0; RING_ADD_EQ_0]);;

let ABC_POLAR_SIGNS_CHI_ADD4 = prove
 (`!(l:L ring) (h:int->L) a b c d.
        field_extension(integer_mod_ring 2,l) h /\
        a IN ring_carrier l /\ b IN ring_carrier l /\
        c IN ring_carrier l /\ d IN ring_carrier l
        ==> abc_polar_signs_chi l h a * abc_polar_signs_chi l h b *
            abc_polar_signs_chi l h c * abc_polar_signs_chi l h d =
            abc_polar_signs_chi l h (ring_add l a (ring_add l b (ring_add l c d)))`,
  ASM_SMT_TAC[RING_ADD; ABC_POLAR_SIGNS_CHI_ADD]);;

let ABC_POLAR_SIGNS_CRITERION = prove
 (`!(II:A->bool) (a:A->B->real) (v:B->real) (S:B->bool).
        FINITE II /\ FINITE S /\
        (!i j. i IN II /\ j IN S ==> a i j pow 2 = &1) /\
        (!r j k l. r IN S /\ j IN S /\ k IN S /\ l IN S /\
                   ~(r = j) /\ ~(r = k) /\ ~(r = l)
                   ==> sum II (\i. a i r * a i j * a i k * a i l) = &0)
        ==> sum II (\i. sum S (\j. a i j * v j) pow 2) =
            &(CARD II) * sum S (\j. v j pow 2) /\
            sum II (\i. sum S (\j. a i j * v j) pow 4) <=
            &3 * &(CARD II) * sum S (\j. v j pow 2) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "hz")))) THEN
  SUBGOAL_THEN
   `!TS. FINITE TS
         ==> TS SUBSET S
             ==> sum II (\i. sum TS (\j. (a:A->B->real) i j * v j) pow 2) =
                 &(CARD(II:A->bool)) * sum TS (\j. (v:B->real) j pow 2) /\
                 sum II (\i. sum TS (\j. a i j * v j) pow 4) <=
                 &3 * &(CARD II) * sum TS (\j. v j pow 2) pow 2`
  (fun th -> ASM_SIMP_TAC[th; SUBSET_REFL]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES; REAL_ARITH `&0 pow 2 = &0 /\ &0 pow 4 = &0`;
                SUM_0; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B`; `TS:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN
    MP_TAC(MP ih (ASSUME `(TS:B->bool) SUBSET S`))) THEN
  ABBREV_TAC `x = \i:A. sum (TS:B->bool) (\j. (a:A->B->real) i j * v j)` THEN
  SUBGOAL_THEN
   `!i:A. sum (TS:B->bool) (\j. (a:A->B->real) i j * v j) = x i`
  (LABEL_TAC "xd") THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "xd" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h4")) THEN
  SUBGOAL_THEN `sum II (\i:A. (a:A->B->real) i r * x i) = &0`
  (LABEL_TAC "s1") THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC ABC_POLAR_SIGNS_STEP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum (II:A->bool) (\i. (a:A->B->real) i r * a i j * a i j * a i j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      BETA_TAC THEN
      USE_THEN "sq" (MP_TAC o SPECL [`i:A`; `j:B`]) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; CONV_TAC REAL_RING];
      USE_THEN "hz" MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum II (\i:A. (a:A->B->real) i r * x i pow 3) = &0`
  (LABEL_TAC "s3") THENL
   [TRANS_TAC EQ_TRANS
     `sum (II:A->bool) (\i. ((a:A->B->real) i r * x i * x i) * x i)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ALL_TAC] THEN
    EXPAND_TAC "x" THEN MATCH_MP_TAC ABC_POLAR_SIGNS_STEP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum (II:A->bool) (\i. ((a:A->B->real) i r * a i l * x i) * x i)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ALL_TAC] THEN
    EXPAND_TAC "x" THEN MATCH_MP_TAC ABC_POLAR_SIGNS_STEP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum (II:A->bool) (\i. ((a:A->B->real) i r * a i l * a i k) * x i)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ALL_TAC] THEN
    EXPAND_TAC "x" THEN MATCH_MP_TAC ABC_POLAR_SIGNS_STEP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    USE_THEN "hz" (MP_TAC o SPECL [`r:B`; `l:B`; `k:B`; `j:B`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `!i. i IN II ==> (a:A->B->real) i r pow 2 = &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum (II:A->bool) (\i. (v:B->real) r pow 2 +
                           &2 * v r * ((a:A->B->real) i r * x i) + x i pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      BETA_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RING;
      ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
      REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS
     `&(CARD(II:A->bool)) * (v:B->real) r pow 4 +
      &6 * v r pow 2 * (&(CARD II) * sum TS (\j. v j pow 2)) +
      &3 * &(CARD II) * sum TS (\j. v j pow 2) pow 2` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum (II:A->bool) (\i. (v:B->real) r pow 4 +
           &4 * v r pow 3 * ((a:A->B->real) i r * x i) +
           &6 * v r pow 2 * x i pow 2 +
           &4 * v r * (a i r * x i pow 3) + x i pow 4)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `i:A` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC REAL_RING;
        ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
        ASM_SMT_TAC[]];
      SUBGOAL_THEN `&0 <= &(CARD(II:A->bool)) * (v:B->real) r pow 4`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS;
          REAL_ARITH `x pow 4 = (x pow 2) pow 2`; REAL_LE_POW_2];
        REAL_ARITH_TAC]]]);;

let ABC_POLAR_SIGNS_BCH = prove
 (`!(l:L ring) (h:int->L) (JJ:B->bool) (x:B->L).
        field_extension(integer_mod_ring 2,l) h /\ FINITE(ring_carrier l) /\
        FINITE JJ /\ (!j. j IN JJ ==> x j IN ring_carrier l) /\
        (!j j'. j IN JJ /\ j' IN JJ /\ x j = x j' ==> j = j')
        ==> abc_polar_moments (ring_carrier l CROSS ring_carrier l) JJ
              (\i j. abc_polar_signs_chi l h
                       (ring_add l (ring_mul l (FST i) (x j))
                          (ring_mul l (SND i) (ring_pow l (x j) 3))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_moments; AND_FORALL_THM] THEN
  X_GEN_TAC `v:B->real` THEN MATCH_MP_TAC ABC_POLAR_SIGNS_CRITERION THEN
  ASM_SIMP_TAC[FINITE_CROSS; ABC_POLAR_SIGNS_CHI_SQ] THEN
  MAP_EVERY X_GEN_TAC [`r:B`; `j1:B`; `j2:B`; `j3:B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `al = ring_add l (ring_add l (ring_add l ((x:B->L) r) (x j1)) (x j2)) (x j3)` THEN
  ABBREV_TAC
   `be = ring_add l (ring_add l (ring_add l (ring_pow l ((x:B->L) r) 3)
           (ring_pow l (x j1) 3)) (ring_pow l (x j2) 3)) (ring_pow l (x j3) 3)` THEN
  SUBGOAL_THEN `(al:L) IN ring_carrier l /\ (be:L) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (ring_carrier l CROSS ring_carrier l)
      (\i. real_of_int(abc_polar_signs_chi l (h:int->L) (ring_mul l (FST i) al)) *
           real_of_int(abc_polar_signs_chi l h (ring_mul l (SND i) be)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`u:L`; `w:L`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM int_mul_th] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!t. t IN JJ
          ==> ring_add l (ring_mul l u ((x:B->L) t))
                (ring_mul l w (ring_pow l (x t) 3)) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_ADD; RING_MUL; RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_SIGNS_CHI_ADD4; GSYM ABC_POLAR_SIGNS_CHI_ADD; RING_MUL] THEN
    AP_TERM_TAC THEN MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    MP_TAC(ISPECL [`l:L ring`; `u:L`; `w:L`; `(x:B->L) r`; `(x:B->L) j1`;
                   `(x:B->L) j2`; `(x:B->L) j3`]
     (RING_RULE
       `!r u w x1 x2 x3 x4:R.
          ring_add r (ring_add r (ring_mul r u x1) (ring_mul r w (ring_pow r x1 3)))
           (ring_add r (ring_add r (ring_mul r u x2) (ring_mul r w (ring_pow r x2 3)))
            (ring_add r (ring_add r (ring_mul r u x3) (ring_mul r w (ring_pow r x3 3)))
             (ring_add r (ring_mul r u x4) (ring_mul r w (ring_pow r x4 3))))) =
          ring_add r
           (ring_mul r u (ring_add r (ring_add r (ring_add r x1 x2) x3) x4))
           (ring_mul r w (ring_add r (ring_add r (ring_add r (ring_pow r x1 3)
              (ring_pow r x2 3)) (ring_pow r x3 3)) (ring_pow r x4 3)))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (ring_carrier l)
      (\u. real_of_int(abc_polar_signs_chi l (h:int->L) (ring_mul l u al))) *
    sum (ring_carrier l)
      (\w. real_of_int(abc_polar_signs_chi l h (ring_mul l w be)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL; SUM_SUM_PRODUCT; GSYM CROSS] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_SIGNS_CHI_MUL_SUM] THEN
  ASM_SMT_TAC[ABC_POLAR_SIGNS_SIDON]);;

let ABC_POLAR_SIGNS = prove
 (`!u:B->bool.
        !Q:num. 2 <= Q /\ (?b. Q = 2 EXP b)
            ==> !(JJ:B->bool) (n:num).
                  FINITE JJ /\ JJ SUBSET u /\ CARD JJ <= Q /\
                  (Q EXP 2) divides n
                  ==> ?A:num->B->int.
                        (!i j. i < n /\ j IN JJ ==> abs(A i j) = &1) /\
                        abc_polar_moments {i | i < n} JJ A`,
  GEN_TAC THEN
  X_GEN_TAC `Q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:num`)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `2 <= Q` THEN ASM_REWRITE_TAC[EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring 2`; `b:num`] FINITE_FIELD_EXTENSION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_2;
                    ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(int#num) ring`
    (X_CHOOSE_THEN `h:int->int#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `CARD(ring_carrier(l:(int#num) ring)) = Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EXTENSION_DEGREE; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`JJ:B->bool`; `ring_carrier(l:(int#num) ring)`] CARD_LE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:B->int#num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:(int#num) ring`; `h:int->int#num`; `JJ:B->bool`;
                 `x:B->int#num`] ABC_POLAR_SIGNS_BCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC `(Q EXP 2) divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  ABBREV_TAC
   `A0 = \i:(int#num)#(int#num). \j:B.
          abc_polar_signs_chi l h
            (ring_add l (ring_mul l (FST i) ((x:B->int#num) j))
               (ring_mul l (SND i) (ring_pow l (x j) 3)))` THEN
  MP_TAC(ISPECL [`ring_carrier(l:(int#num) ring) CROSS ring_carrier l`;
                 `JJ:B->bool`; `{i:num | i < t}`;
                 `A0:(int#num)#(int#num)->B->int`]
    ABC_POLAR_MOMENTS_REPLICATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_CROSS]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`;
                 `{i:num | i < t} CROSS
                  (ring_carrier(l:(int#num) ring) CROSS ring_carrier l)`]
    CARD_EQ_BIJECTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; FINITE_CROSS; CARD_CROSS; CARD_NUMSEG_LT; EXP_2];
    DISCH_THEN(X_CHOOSE_THEN
      `e:num->num#((int#num)#(int#num))` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`{i:num | i < t} CROSS
                  (ring_carrier(l:(int#num) ring) CROSS ring_carrier l)`;
                 `JJ:B->bool`; `{i:num | i < n}`;
                 `\x:num#((int#num)#(int#num)). (A0:(int#num)#(int#num)->B->int)
                    (SND x)`;
                 `e:num->num#((int#num)#(int#num))`]
    ABC_POLAR_MOMENTS_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  ASM_SMT_TAC[ABC_POLAR_SIGNS_CHI_SQ]);;
