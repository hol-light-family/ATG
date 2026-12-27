(* ========================================================================= *)
(* The product formula over the places of a number field                     *)
(* (TR_ARITH_PLACE_PRODUCT_FORMULA), splitting sums over places into         *)
(* infinite and finite places, and the weights: their sums over the places   *)
(* above a place of Q (1; TR_ARITH_PLACE_SUM_WEIGHT_BASE) and over the       *)
(* places above a place of a subfield (the weight of that place;             *)
(* TR_ARITH_PLACE_SUM_WEIGHT_COMAP).                                         *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml. The sums    *)
(* and products over places are sum and product over tr_arith_place k, which *)
(* also vanish (sum) or equal 1 (product) when the support is infinite. A    *)
(* place of Q is b:num option with b = NONE or b = SOME p for a prime p.     *)
(*                                                                           *)
(* The weight sums are proved from the fundamental identities of ANT         *)
(* (NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q, NUMBER_FIELD_FUNDAMENTAL_IDENTITY)  *)
(* and the number of extensions of a complex embedding                       *)
(* (TR_ARITH_COMPLEX_EMBEDDING_EXTENSIONS_HAS_SIZE).                         *)
(* TR_ARITH_PLACE_FINSUM_SPLIT is the additive form of                       *)
(* TR_ARITH_PLACE_FINPROD_SPLIT. TR_ARITH_PLACE_RAT_DEG and                  *)
(* TR_ARITH_PLACE_RAT_WEIGHT are stated for every number field of degree 1.  *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/relative_degree.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Splitting sums and products over the places.                              *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_ITERATE_PLACE_SPLIT = prove
 (`!op (k:K ring) (f:(K->real)+(K->bool)->D).
        monoidal op /\ FINITE(support op f (tr_arith_place k))
        ==> iterate op (tr_arith_place k) f =
            op (iterate op (infinite_places k) (f o INL))
               (iterate op (tr_arith_fin_place k) (f o INR))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:(K->real)+(K->bool)->D`;
    `IMAGE (INL:(K->real)->(K->real)+(K->bool)) (infinite_places(k:K ring))`;
    `IMAGE (INR:(K->bool)->(K->real)+(K->bool)) (tr_arith_fin_place(k:K ring))`]
   (MATCH_MP (ISPEC `op:D->D->D` ITERATE_UNION_GEN)
             (ASSUME `monoidal (op:D->D->D)`))) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_place]) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `support (op:D->D->D) (f:(K->real)+(K->bool)->D)
                     (IMAGE INL (infinite_places (k:K ring)) UNION
                      IMAGE INR (tr_arith_fin_place k))` THEN
        ASM_REWRITE_TAC[support] THEN SET_TAC[]) THEN
    REWRITE_TAC[support; DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                NOT_IN_EMPTY; IN_IMAGE] THEN
    MESON_TAC[distinctness "sum"];
    DISCH_TAC] THEN
  ASM_SMT_TAC[ITERATE_IMAGE; tr_arith_place]);;

let TR_ARITH_PLACE_FINPROD_SPLIT = prove
 (`!(k:A ring) (f:(A->real)+(A->bool)->real).
        number_field k /\
        FINITE {v | v IN tr_arith_place k /\ ~(f v = &1)}
        ==> product (tr_arith_place k) f =
            product (infinite_places k) (\w. f(INL w)) *
            product (tr_arith_fin_place k) (\P. f(INR P))`,
  ASM_SIMP_TAC[product; TR_ARITH_ITERATE_PLACE_SPLIT; MONOIDAL_REAL_MUL; support;
    NEUTRAL_REAL_MUL; o_DEF]);;

let TR_ARITH_PLACE_FINSUM_SPLIT = prove
 (`!(k:A ring) (f:(A->real)+(A->bool)->real).
        number_field k /\
        FINITE {v | v IN tr_arith_place k /\ ~(f v = &0)}
        ==> sum (tr_arith_place k) f =
            sum (infinite_places k) (\w. f(INL w)) +
            sum (tr_arith_fin_place k) (\P. f(INR P))`,
  ASM_SIMP_TAC[sum; TR_ARITH_ITERATE_PLACE_SPLIT; MONOIDAL_REAL_ADD; support;
    NEUTRAL_REAL_ADD; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The product formula.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_FIN_PLACE_PRODUCT_FINITE_PLACES = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k
        ==> product (tr_arith_fin_place k)
              (\P. tr_arith_fin_place_abv k P x pow tr_arith_fin_place_deg k P) =
            product {v | v IN finite_places k /\ ~(v x = &1)} (\v. v x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_POW_DEG] THEN
  MP_TAC(ISPECL [`finite_place (k:A ring)`; `\v:A->real. v x`;
                 `tr_arith_fin_place (k:A ring)`] PRODUCT_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    ASM_MESON_TAC[FINITE_PLACE_INJ];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[tr_arith_fin_place; finite_places; PRODUCT_SUPERSET]);;

let TR_ARITH_PLACE_FINPROD_ABV_POW_DEG = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> product (tr_arith_place k)
              (\v. tr_arith_place_abv k v x pow tr_arith_place_deg k v) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\v. tr_arith_place_abv k v (x:A) pow tr_arith_place_deg k v`]
    TR_ARITH_PLACE_FINPROD_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_ONE; REAL_POW_ONE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_arith_place_abv; tr_arith_place_deg] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_PRODUCT_FINITE_PLACES;
    NUMBER_FIELD_PRODUCT_FORMULA_PLACES]);;

let TR_ARITH_PLACE_PRODUCT_FORMULA = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> sum (tr_arith_place k)
              (\v. tr_arith_place_weight k v * log(tr_arith_place_abv k v x)) =
            &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {v | v IN tr_arith_place k /\
                       ~(tr_arith_place_abv k v (x:A) = &1)}` THEN
  SUBGOAL_THEN `!v. v IN S ==> v IN tr_arith_place (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (tr_arith_place k)
        (\v. tr_arith_place_weight k v * log(tr_arith_place_abv k v x)) =
    sum S (\v. tr_arith_place_weight k v * log(tr_arith_place_abv k v (x:A)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN
    EXPAND_TAC "S" THEN ASM_SMT_TAC[LOG_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v. tr_arith_place_abv k v (x:A) pow tr_arith_place_deg k v`;
    `S:((A->real)+(A->bool))->bool`] LOG_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; ABSOLUTE_VALUE_POS_LT; TR_ARITH_PLACE_ABSOLUTE_VALUE;
      TR_ARITH_PLACE_EVENTUALLY_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product S (\v. tr_arith_place_abv k v (x:A) pow tr_arith_place_deg k v) =
    &1`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL TR_ARITH_PLACE_FINPROD_ABV_POW_DEG) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
    EXPAND_TAC "S" THEN ASM_SMT_TAC[REAL_POW_ONE];
    REWRITE_TAC[LOG_1] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `sum S (\v. tr_arith_place_weight k v * log(tr_arith_place_abv k v (x:A))) =
    inv(&(extension_degree (subfield_generated k {},k) I)) *
    sum S (\v. log(tr_arith_place_abv k v x pow tr_arith_place_deg k v))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_LMUL; SUM_EQ; LOG_POW; tr_arith_place_weight; ABSOLUTE_VALUE_POS_LT;
      TR_ARITH_PLACE_ABSOLUTE_VALUE];
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
    REWRITE_TAC[REAL_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Weights under restriction to a subfield.                                  *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_COMPLEX_EMBEDDING_EXTENSIONS_HAS_SIZE = prove
 (`!(k:A ring) (l:B ring) h g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        g IN complex_embeddings k
        ==> ring_homomorphism_extensions (k,l,complex_ring) (h,g) HAS_SIZE
            extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_SIZE_RING_HOMOMORPHISM_EXTENSIONS THEN
  REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SEPARABLE_EXTENSION_CHAR0; FINITE_IMP_ALGEBRAIC_EXTENSION; number_field];
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM]]);;

let TR_ARITH_EXTENSION_RES_NORM = prove
 (`!(k:A ring) (l:B ring) h g G.
        g IN complex_embeddings k /\
        G IN ring_homomorphism_extensions (k,l,complex_ring) (h,g)
        ==> (\x. if x IN ring_carrier k then norm(G(h x))
                 else norm(ARB:complex)) = (\x. norm(g x))`,
  REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings; IN_ELIM_THM;
              IN_EXTENSIONAL] THEN
  ASM_SMT_TAC[]);;

let TR_ARITH_SUM_COMPLEX_EMBEDDINGS_EXTENSIONS = prove
 (`!(k:A ring) (m:B ring) h f.
        number_field m /\ ring_homomorphism(k,m) h
        ==> sum (complex_embeddings m) f =
            sum (complex_embeddings k)
                (\g. sum (ring_homomorphism_extensions (k,m,complex_ring) (h,g))
                         f)`,
  ASM_SIMP_TAC[sum; ITERATE_COMPLEX_EMBEDDINGS_EXTENSIONS; MONOIDAL_REAL_ADD]);;

let TR_ARITH_PLACE_SUM_WEIGHT_COMAP_INF = prove
 (`!(k:A ring) (l:B ring) h w0.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        w0 IN infinite_places k
        ==> sum (infinite_places l)
              (\w. if (\x. if x IN ring_carrier k then w(h x)
                           else norm(ARB:complex)) = w0
                   then tr_arith_place_weight l (INL w) else &0) =
            tr_arith_place_weight k (INL w0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_DEGREE_POS) THEN
  MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_DEGREE_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_arith_place_weight; tr_arith_place_deg] THEN
  SUBGOAL_THEN
   `!w:B->real.
      (if (\x. if x IN ring_carrier k then w(h x) else norm(ARB:complex)) = w0
       then &(CARD {g | g IN complex_embeddings l /\ (\x. norm(g x)) = w}) /
            &(extension_degree (subfield_generated k {},k) I *
              extension_degree (k,l) h)
       else &0) =
      &(CARD {g | g IN complex_embeddings l /\ (\x. norm(g x)) = w}) *
      (\w. if (\x. if x IN ring_carrier k then w((h:A->B) x)
                   else norm(ARB:complex)) = w0
           then inv(&(extension_degree (subfield_generated k {},k) I *
                      extension_degree (k,l) h))
           else &0) w`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE_PLACES_SUM] THEN
  ASM_SIMP_TAC[TR_ARITH_SUM_COMPLEX_EMBEDDINGS_EXTENSIONS] THEN
  ABBREV_TAC `N = extension_degree (subfield_generated k {},(k:A ring)) I *
                  extension_degree (k,(l:B ring)) h` THEN
  TRANS_TAC EQ_TRANS `sum (complex_embeddings k) (\g:A->complex. &(extension_degree (k,(l:B
    ring)) h) * (if (\x. norm(g x)) = w0 then inv(&N) else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_COMPLEX_EMBEDDING_EXTENSIONS_HAS_SIZE; HAS_SIZE; SUM_EQ;
     TR_ARITH_EXTENSION_RES_NORM; SUM_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_LMUL; GSYM SUM_RESTRICT_SET; SUM_CONST; FINITE_RESTRICT;
    FINITE_COMPLEX_EMBEDDINGS] THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,(l:B ring)) h = 0) /\
                ~(extension_degree (subfield_generated k {},(k:A ring)) I = 0)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "N" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_FIELD);;

let TR_ARITH_FIN_PLACE_ABOVE_SET = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        P IN tr_arith_fin_place k
        ==> {Q | Q IN tr_arith_fin_place l /\ tr_arith_fin_place_comap k h Q = P} =
            {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(P:A->bool) IN tr_arith_fin_place k`) THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:A. x IN P /\ x IN ring_carrier k /\ ~(x = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
     RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) x = ring_0 l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_HOM_NONZERO; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[tr_arith_fin_place_comap] THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) (Q:B->bool)` THEN
  ASM_SIMP_TAC[GSYM RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION; NUMBER_FIELD_IMP_FIELD] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `IMAGE (h:A->B) P SUBSET {ring_0 l}` THEN
  UNDISCH_TAC `(x:A) IN P` THEN UNDISCH_TAC `~((h:A->B) x = ring_0 l)` THEN
  SET_TAC[]);;

let TR_ARITH_PLACE_SUM_WEIGHT_COMAP_FIN = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        P IN tr_arith_fin_place k
        ==> sum (tr_arith_fin_place l)
              (\Q. if tr_arith_fin_place_comap k h Q = P
                   then tr_arith_place_weight l (INR Q) else &0) =
            tr_arith_place_weight k (INR P)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_RESTRICT_SET; TR_ARITH_FIN_PLACE_ABOVE_SET] THEN
  MP_TAC(ASSUME `(P:A->bool) IN tr_arith_fin_place k`) THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `Qs = {Q | prime_ideal (ring_of_integers l) Q /\
                       IMAGE (h:A->B) P SUBSET Q}` THEN
  SUBGOAL_THEN `FINITE(Qs:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{Q | prime_ideal (ring_of_integers l) Q /\
                     ring_of_num l (tr_arith_fin_place_res_prime k (P:A->bool))
                     IN (Q:B->bool)}` THEN
    ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q; TR_ARITH_FIN_PLACE_RES_PRIME; IN_IMAGE;
      TR_ARITH_FIN_PLACE_RES_PRIME_MEM; RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `sum Qs (\Q. &(ramification_index (ring_of_integers k,ring_of_integers
    l) (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers l) h Q) *
    (&(tr_arith_fin_place_deg k (P:A->bool)) / &(extension_degree (subfield_generated l
    {},(l:B ring)) I)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN EXPAND_TAC "Qs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_arith_place_weight; tr_arith_place_deg;
                tr_arith_fin_place_deg; tr_arith_fin_place_e;
                tr_arith_fin_place_f] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_RESIDUE_DEGREE_TOWER_Q) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_RMUL; GSYM REAL_OF_NUM_SUM; tr_arith_place_weight;
    tr_arith_place_deg] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_DEGREE_POS) THEN
  MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_DEGREE_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; DE_MORGAN_THM] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_FIELD);;

let TR_ARITH_PLACE_SUM_WEIGHT_COMAP = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        v IN tr_arith_place k
        ==> sum (tr_arith_place l)
              (\w. if tr_arith_place_comap k h w = v
                   then tr_arith_place_weight l w else &0) =
            tr_arith_place_weight k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
    `\w. if tr_arith_place_comap k (h:A->B) w = v
         then tr_arith_place_weight l w else &0`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_COMAP];
    DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `(v:(A->real)+(A->bool)) IN tr_arith_place k` THEN
  SPEC_TAC(`v:(A->real)+(A->bool)`,`v:(A->real)+(A->bool)`) THEN
  ASM_SIMP_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_comap; injectivity "sum";
    distinctness "sum"; SUM_0; REAL_ADD_RID; REAL_ADD_LID;
    TR_ARITH_PLACE_SUM_WEIGHT_COMAP_INF; TR_ARITH_PLACE_SUM_WEIGHT_COMAP_FIN]);;

let TR_ARITH_PLACE_COMAP_SURJECTIVE = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        v IN tr_arith_place k
        ==> ?w. w IN tr_arith_place l /\ tr_arith_place_comap k h w = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_PLACE_SUM_WEIGHT_COMAP) THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; SUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Weights over the places of Q.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PLACE_SUM_WEIGHT_INF = prove
 (`!k:A ring.
        number_field k
        ==> sum (infinite_places k) (\w. tr_arith_place_weight k (INL w)) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_arith_place_weight; tr_arith_place_deg; real_div; SUM_RMUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `\w:A->real. &1`] INFINITE_PLACES_SUM) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_COMPLEX_EMBEDDINGS] THEN
  MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_DEGREE_POS) THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  CONV_TAC REAL_FIELD);;

let TR_ARITH_FIN_PLACE_P_PLACE_EQ = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> tr_arith_p_place k p =
            {P | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; tr_arith_p_place; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN EQ_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
      SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
      ASM_MESON_TAC[TR_ARITH_FIN_PLACE_RES_PRIME_MEM]];
    SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
     [REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
     ASM_SMT_TAC[TR_ARITH_RING_OF_NUM_NONZERO; PRIME_0];
      ASM_MESON_TAC[TR_ARITH_FIN_PLACE_PRIME_MEM_IFF]]]);;

let TR_ARITH_PLACE_SUM_WEIGHT_BASE = prove
 (`!(k:A ring) b.
        number_field k /\ (b = NONE \/ ?p. prime p /\ b = SOME p)
        ==> sum (tr_arith_place k)
              (\v. if tr_arith_place_base k v = b
                   then tr_arith_place_weight k v else &0) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\v. if tr_arith_place_base (k:A ring) v = (b:num option)
         then tr_arith_place_weight k v else &0`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
     ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_BASE];
     DISCH_THEN SUBST1_TAC]) THEN
  ASM_REWRITE_TAC[tr_arith_place_base; distinctness "option"; SUM_0; REAL_ADD_RID;
    REAL_ADD_LID] THEN
  ASM_SIMP_TAC[TR_ARITH_PLACE_SUM_WEIGHT_INF] THEN
  REWRITE_TAC[injectivity "option"; GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{P | P IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k P = p} =
    tr_arith_p_place (k:A ring) p`
  SUBST1_TAC THENL [REWRITE_TAC[tr_arith_p_place]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ; tr_arith_place_weight; tr_arith_place_deg;
    real_div; SUM_RMUL; GSYM REAL_OF_NUM_SUM; tr_arith_fin_place_deg; tr_arith_fin_place_e;
    tr_arith_fin_place_f; NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q;
    NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_DEGREE_POS) THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  CONV_TAC REAL_FIELD);;

let TR_ARITH_PLACE_BASE_SURJECTIVE = prove
 (`!(k:A ring) b.
        number_field k /\ (b = NONE \/ ?p. prime p /\ b = SOME p)
        ==> ?v. v IN tr_arith_place k /\ tr_arith_place_base k v = b`,
  ASM_SMT_TAC[TR_ARITH_PLACE_SUM_WEIGHT_BASE; SUM_EQ_0]);;

let TR_ARITH_PLACE_WEIGHT_LE_ONE = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> tr_arith_place_weight k v <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_arith_place_base (k:A ring) v = NONE \/
                ?p. prime p /\ tr_arith_place_base k v = SOME p`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(v:(A->real)+(A->bool)) IN tr_arith_place k` THEN
    SPEC_TAC(`v:(A->real)+(A->bool)`,`v:(A->real)+(A->bool)`) THEN
    ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_base;
      TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_arith_place_base (k:A ring) v`]
    TR_ARITH_PLACE_SUM_WEIGHT_BASE) THEN
  ASM_REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[SUM_SING; SUM_SUBSET_SIMPLE; TR_ARITH_PLACE_FINITE_BASE;
    TR_ARITH_PLACE_WEIGHT_POS]);;

let TR_ARITH_PLACE_INV_FINRANK_LE_WEIGHT = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> inv(&(extension_degree (subfield_generated k {},k) I)) <=
            tr_arith_place_weight k v`,
  ASM_SMT_TAC[tr_arith_place_weight; REAL_MUL_LID; REAL_LE_RMUL; REAL_LE_INV_EQ;
    REAL_OF_NUM_LE; TR_ARITH_PLACE_DEG_POS]);;

let TR_ARITH_PLACE_DEG_LE_FINRANK = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> tr_arith_place_deg k v <=
            extension_degree (subfield_generated k {},k) I`,
  ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_LE_ONE; tr_arith_place_weight; NUMBER_FIELD_DEGREE_POS;
    REAL_LE_LDIV_EQ]);;

let TR_ARITH_PLACE_RAT_DEG = prove
 (`!(k:A ring) v.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        v IN tr_arith_place k
        ==> tr_arith_place_deg k v = 1`,
  ASM_SMT_TAC[TR_ARITH_PLACE_DEG_LE_FINRANK; TR_ARITH_PLACE_DEG_POS]);;

let TR_ARITH_PLACE_RAT_WEIGHT = prove
 (`!(k:A ring) v.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        v IN tr_arith_place k
        ==> tr_arith_place_weight k v = &1`,
  ASM_SMT_TAC[tr_arith_place_weight; TR_ARITH_PLACE_RAT_DEG]);;

