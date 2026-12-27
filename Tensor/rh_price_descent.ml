(* ========================================================================= *)
(* The global price from the local input (the ultralimit step); the theorem  *)
(* itself is RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL of                        *)
(* Tensor/rh_price_global.ml, this file has its steps.                       *)
(* Finite descent: the product formula over a number field can be            *)
(* tested on tensors over a subfield, keeping thermal samples above the      *)
(* places downstairs (the archimedean term is invariant). Global model:      *)
(* choose cold prices with the product formula over the stages (finite       *)
(* extensions of Q inside C containing i, a directed set), take an           *)
(* ultrafilter limit of them along the projections of the algebraic field A  *)
(* to the stages, and pass the estimates to the limit (the valuations of     *)
(* each element stabilize along the ultrafilter).                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml,              *)
(* Tensor/rh_price_limit.ml and Tensor/rh_price_sampling.ml).                *)
(* - A cold price H on a field a and its product formula are                 *)
(*   rh_cold_price a H and rh_cold_price_product_formula a H. The local      *)
(*   input (for the number fields inside C containing i) is no hypothesis    *)
(*   of RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL: its proof cites               *)
(*   RH_PRICE_LOCAL_PRODUCT_FORMULA of Tensor/rh_price_envelope_close.ml,    *)
(*   and therefore the theorem stands in Tensor/rh_price_global.ml, which    *)
(*   loads both files.                                                       *)
(* - The field A of RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL is a subfield of C *)
(*   of algebraic numbers: A = subfield_generated complex_ring Ac for a set  *)
(*   Ac of algebraic numbers (Ac SUBSET ring_carrier algebraic_numbers).     *)
(*   Every such field is algebraic over Q of characteristic zero, and every  *)
(*   algebraic extension of Q embeds into C; here the embedding is the       *)
(*   inclusion. Tensor/rh_price_global.ml uses the case                      *)
(*   Ac = ring_carrier algebraic_numbers, the field algebraic_numbers.       *)
(* - The steps. Finite descent is RH_PRICE_DESCENT_FROM_SUBFIELD, with       *)
(*   RH_PRICE_DESCENT_ARCH_MAP for the archimedean term and                  *)
(*   RH_PRICE_DESCENT_WEIGHT_ABOVE for the weights of the places above a     *)
(*   finite place. A stage is a finite set S of algebraic numbers with       *)
(*   ii IN S (rh_price_descent_stage); its field rh_price_descent_field S is *)
(*   a number field that contains ii (RH_PRICE_DESCENT_FIELD), and the       *)
(*   stages ordered by inclusion are the net rh_price_descent_net            *)
(*   (RH_PRICE_DESCENT_EVENTUALLY). The model is rh_price_model with the     *)
(*   projections rh_price_descent_proj (x -> if x IN field then x else 0),   *)
(*   along an ultrafilter u (lib_ultrafilter u) finer than the net of the    *)
(*   stages: lib_tendsto (\x. x) u rh_price_descent_net                      *)
(*   (RH_PRICE_DESCENT_MODEL). The valuations stabilize by                   *)
(*   RH_PRICE_DESCENT_STABLE, and the samples pass to the limit by           *)
(*   RH_PRICE_DESCENT_SAMPLE_LIMIT.                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/algebraic_numbers.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_sampling.ml";;
needs "Tensor/rh_price_limit.ml";;
needs "Tensor/tr_arith_place_relative_lemmas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_DESCENT_ARCH_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (X:C->bool) TT.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_price_arch l X (\x. h (TT x)) = rh_price_arch k X TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_arch] THEN
  ABBREV_TAC
   `c = \w:B->real. (\x. if x IN ring_carrier k then w((h:A->B) x)
                         else norm(ARB:complex))` THEN
  ABBREV_TAC
   `G = \w0:A->real. if rh_price_arch_eu w0 X (TT:C->A) = &0 then &0
                     else log(rh_price_arch_eu w0 X TT)` THEN
  SUBGOAL_THEN
   `!w:B->real. rh_price_arch_eu w X (\x. (h:A->B) ((TT:C->A) x)) =
                rh_price_arch_eu ((c:(B->real)->(A->real)) w) X TT`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[rh_price_arch_eu] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (infinite_places l)
        (\w:B->real. tr_arith_place_weight l (INL w) *
                     (G:(A->real)->real) ((c:(B->real)->(A->real)) w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "G" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (infinite_places k)
        (\w0:A->real. tr_arith_place_weight k (INL w0) * (G:(A->real)->real) w0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "G" THEN REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`c:(B->real)->(A->real)`;
                 `\w:B->real. tr_arith_place_weight l (INL w) *
                              (G:(A->real)->real) ((c:(B->real)->(A->real)) w)`;
                 `infinite_places (l:B ring)`; `infinite_places (k:A ring)`]
         SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_ARITH_INFINITE_PLACE_COMAP_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `w0:A->real` THEN DISCH_TAC THEN
  BETA_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {w | w IN infinite_places l /\ (c:(B->real)->(A->real)) w = w0}
        (\w:B->real. tr_arith_place_weight l (INL w) * (G:(A->real)->real) w0)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN
  MP_TAC(SPEC_ALL TR_ARITH_PLACE_SUM_WEIGHT_COMAP_INF) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN REWRITE_TAC[]);;

let RH_PRICE_DESCENT_ARGMAX = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f y <= f x`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:A->real) s` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_PRICE_DESCENT_MONO = prove
 (`!(k:C ring) (l:B ring) (i:C->B).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) i
        ==> ring_monomorphism (k,l) i`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
              RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL]);;

let RH_PRICE_DESCENT_WEIGHT_ABOVE = prove
 (`!(k:C ring) (l:B ring) (i:C->B) v.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) i /\
        v IN tr_arith_fin_place k
        ==> sum (tr_arith_fin_place_above k l i v)
                (\w. tr_arith_place_weight l (INR w)) =
            tr_arith_place_weight k (INR v)`,
  REWRITE_TAC[tr_arith_fin_place_above; SUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_SUM_WEIGHT_COMAP_FIN]);;

let RH_PRICE_DESCENT_FROM_SUBFIELD = prove
 (`!(a:A ring) (H:plane_price) (l:B ring) (jj:B->A)
    (k:C ring) (i:C->B) L TT s t.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) i /\
        rh_cold_price_product_formula_at a H l jj /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < t
        ==> ?(w:(C->bool)->B->bool) (av:(C->bool)->A->real)
             (price:(C->bool)->plane_price).
              (!v. v IN s
                   ==> w v IN tr_arith_fin_place l /\
                       rh_cold_price_sample a H l jj t (w v) (av v) (price v) /\
                       (!x. x IN ring_carrier k
                            ==> av v (jj (i x)) =
                                tr_arith_fin_place_abv k v x rpow t)) /\
              &0 <= sum s (\v. tr_arith_place_weight k (INR v) *
                               (rh_flex_price_real (price v) L
                                  (\x. jj (i (TT x))) -
                                rh_flex_price_real H L (\x. jj (i (TT x))))) +
                    t * rh_price_arch k (tr_tensor_layout_fmt L) TT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_DESCENT_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->C) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `J = {(v,w) | v IN s /\
                 w IN tr_arith_fin_place_above (k:C ring) (l:B ring) i v}` THEN
  SUBGOAL_THEN `FINITE (J:(C->bool)#(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; TR_ARITH_FIN_PLACE_ABOVE_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
                 `l:B ring`; `jj:B->A`; `L:(real^2)layout`;
                 `\x. (i:C->B) ((TT:idx->C) x)`;
                 `J:(C->bool)#(B->bool)->bool`;
                 `SND:(C->bool)#(B->bool)->B->bool`; `t:real`]
         RH_COLD_PRICE_PRODUCT_FORMULA_AT_QUERY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE];
      EXISTS_TAC `x:idx` THEN ASM_SMT_TAC[ring_monomorphism; RING_0; RING_HOMOMORPHISM_0];
      EXPAND_TAC "J" THEN ASM_SIMP_TAC[FORALL_IN_GSPEC; tr_arith_fin_place_above; IN_ELIM_THM];
      EXPAND_TAC "J" THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REWRITE_TAC[FORALL_IN_GSPEC; tr_arith_fin_place_above; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `av0:(C->bool)#(B->bool)->A->real`
   (X_CHOOSE_THEN `price0:(C->bool)#(B->bool)->plane_price`
     (CONJUNCTS_THEN2 (LABEL_TAC "samp") (LABEL_TAC "sum")))) THEN
  ABBREV_TAC
   `g = \(v:C->bool) (w:B->bool).
          rh_flex_price_real
            ((price0:(C->bool)#(B->bool)->plane_price)
               (v,w)) L (\x. (jj:B->A) ((i:C->B) ((TT:idx->C) x)))` THEN
  SUBGOAL_THEN
   `?w. !v. v IN s
            ==> (w:(C->bool)->B->bool) v IN
                  tr_arith_fin_place_above (k:C ring) (l:B ring) i v /\
                !w'. w' IN tr_arith_fin_place_above k l i v
                     ==> (g:(C->bool)->(B->bool)->real) v w' <= g v (w v)`
  (X_CHOOSE_THEN `w:(C->bool)->B->bool` (LABEL_TAC "wmax")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `v:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_PRICE_DESCENT_ARGMAX THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABOVE_FINITE; TR_ARITH_FIN_PLACE_ABOVE_NONEMPTY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:(C->bool)->B->bool`;
    `\v. (av0:(C->bool)#(B->bool)->A->real) (v,(w:(C->bool)->B->bool) v)`;
    `\v. (price0:(C->bool)#(B->bool)->plane_price) (v,(w:(C->bool)->B->bool) v)`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:C->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    REMOVE_THEN "wmax" (MP_TAC o SPEC `v:C->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(w:(C->bool)->B->bool) v IN
                   tr_arith_fin_place_above (k:C ring) (l:B ring) i v` THEN
    REWRITE_TAC[tr_arith_fin_place_above; IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "samp" (MP_TAC o SPEC `(v:C->bool),(w:(C->bool)->B->bool) v`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY EXISTS_TAC [`v:C->bool`; `(w:(C->bool)->B->bool) v`] THEN
      ASM_REWRITE_TAC[tr_arith_fin_place_above; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [rh_cold_price_sample]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; TR_ARITH_FIN_PLACE_ABV_COMAP];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = rh_flex_price_real (H:plane_price) L
          (\x. (jj:B->A) ((i:C->B) ((TT:idx->C) x)))` THEN
  REMOVE_THEN "sum" MP_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_DESCENT_ARCH_MAP] THEN
  SUBGOAL_THEN
   `sum (J:(C->bool)#(B->bool)->bool)
        (\j. tr_arith_place_weight l (INR (SND j)) *
             (rh_flex_price_real
                ((price0:(C->bool)#(B->bool)->plane_price) j)
                L (\x. (jj:B->A) ((i:C->B) ((TT:idx->C) x))) - c)) =
    sum s (\v. sum (tr_arith_fin_place_above (k:C ring) (l:B ring) i v)
                   (\w'. tr_arith_place_weight l (INR w') *
                         ((g:(C->bool)->(B->bool)->real) v w' - c)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "J" THEN EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[SUM_SUM_PRODUCT; TR_ARITH_FIN_PLACE_ABOVE_FINITE] THEN MATCH_MP_TAC SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> &0 <= x + z ==> &0 <= y + z`) THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:C->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "wmax" (MP_TAC o SPEC `v:C->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (tr_arith_fin_place_above (k:C ring) (l:B ring) i v)
        (\w'. tr_arith_place_weight l (INR w') *
              ((g:(C->bool)->(B->bool)->real) v ((w:(C->bool)->B->bool) v) - c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABOVE_FINITE] THEN
    X_GEN_TAC `w':B->bool` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC TR_ARITH_PLACE_WEIGHT_POS THEN
      ASM_REWRITE_TAC[tr_arith_place; IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `w':B->bool` THEN
      UNDISCH_TAC `w' IN tr_arith_fin_place_above (k:C ring) (l:B ring) i v` THEN
      SIMP_TAC[tr_arith_fin_place_above; IN_ELIM_THM];
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - c <= y - c`) THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SUM_RMUL] THEN
    ASM_SMT_TAC[RH_PRICE_DESCENT_WEIGHT_ABOVE]]);;

let rh_price_descent_stage = new_definition
 `rh_price_descent_stage (S:complex->bool) <=>
    FINITE S /\ S SUBSET ring_carrier algebraic_numbers /\ ii IN S`;;

let rh_price_descent_net = new_definition
 `rh_price_descent_net =
    lib_net_of {{S' | rh_price_descent_stage S' /\ S SUBSET S'} |
                rh_price_descent_stage S}`;;

let RH_PRICE_DESCENT_II = prove
 (`ii IN ring_carrier algebraic_numbers`,
  MP_TAC(SPEC `4` ALGEBRAIC_NUMBERS_ROOT_OF_UNITY) THEN
  REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `cexp(Cx(&2 * pi) * ii / Cx(&4)) = ii` (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `Cx(&2 * pi) * ii / Cx(&4) = ii * Cx(pi / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
  CONV_TAC COMPLEX_RING);;

let RH_PRICE_DESCENT_STAGE_FIELD = prove
 (`!S. rh_price_descent_stage S
       ==> number_field (subfield_generated complex_ring S) /\
           ii IN ring_carrier (subfield_generated complex_ring S) /\
           S SUBSET ring_carrier (subfield_generated complex_ring S)`,
  ASM_SMT_TAC[rh_price_descent_stage; SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET;
    COMPLEX_RING_CLAUSES; NUMBER_FIELD_SUBFIELD_GENERATED_ALGEBRAIC; FIELD_COMPLEX_RING;
    RING_CHAR_COMPLEX_RING; IN_ALGEBRAIC_NUMBERS]);;

let RH_PRICE_DESCENT_STAGE_UNION = prove
 (`!S S1. rh_price_descent_stage S /\ rh_price_descent_stage S1
          ==> rh_price_descent_stage (S UNION S1)`,
  ASM_SIMP_TAC[rh_price_descent_stage; FINITE_UNION; UNION_SUBSET; IN_UNION]);;

let RH_PRICE_DESCENT_STAGE_II = prove
 (`rh_price_descent_stage {ii}`,
  REWRITE_TAC[rh_price_descent_stage; FINITE_SING; IN_SING; SING_SUBSET;
              RH_PRICE_DESCENT_II]);;

let RH_PRICE_DESCENT_EVENTUALLY = prove
 (`!p. eventually p rh_price_descent_net <=>
       ?S0. rh_price_descent_stage S0 /\
            !S. rh_price_descent_stage S /\ S0 SUBSET S ==> p S`,
  GEN_TAC THEN REWRITE_TAC[rh_price_descent_net] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LIB_EVENTUALLY_NET_OF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `S:complex->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `S1:complex->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `S UNION S1:complex->bool` THEN
    ASM_SIMP_TAC[RH_PRICE_DESCENT_STAGE_UNION] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_DESCENT_STAGE_II]);;

let RH_PRICE_DESCENT_NET_NONTRIVIAL = prove
 (`~trivial_limit rh_price_descent_net`,
  REWRITE_TAC[trivial_limit; RH_PRICE_DESCENT_EVENTUALLY] THEN
  MESON_TAC[SUBSET_REFL]);;

let rh_price_descent_field = new_definition
 `rh_price_descent_field (S:complex->bool) =
    subfield_generated complex_ring
      (if rh_price_descent_stage S then S else {ii})`;;

let rh_price_descent_proj = new_definition
 `rh_price_descent_proj (S:complex->bool) (x:complex) =
    if x IN ring_carrier (rh_price_descent_field S) then x else Cx(&0)`;;

let RH_PRICE_DESCENT_SFG_OPS = prove
 (`!X. ring_0 (subfield_generated complex_ring X) = Cx(&0) /\
       ring_1 (subfield_generated complex_ring X) = Cx(&1) /\
       ring_add (subfield_generated complex_ring X) = (+) /\
       ring_mul (subfield_generated complex_ring X) = ( * )`,
  MATCH_ACCEPT_TAC RH_PRICE_HEIGHT_PROFILE_SFG_OPS);;

let RH_PRICE_DESCENT_FIELD = prove
 (`!S. number_field (rh_price_descent_field S) /\
       ii IN ring_carrier (rh_price_descent_field S) /\
       ring_0 (rh_price_descent_field S) = Cx(&0) /\
       ring_1 (rh_price_descent_field S) = Cx(&1) /\
       ring_add (rh_price_descent_field S) = (+) /\
       ring_mul (rh_price_descent_field S) = ( * ) /\
       (rh_price_descent_stage S
        ==> S SUBSET ring_carrier (rh_price_descent_field S))`,
  ASM_SMT_TAC[rh_price_descent_field; RH_PRICE_DESCENT_SFG_OPS; RH_PRICE_DESCENT_STAGE_FIELD;
    RH_PRICE_DESCENT_STAGE_II]);;

let RH_PRICE_DESCENT_ALGEBRAIC = prove
 (`!Ac. Ac SUBSET ring_carrier algebraic_numbers
        ==> ring_carrier (subfield_generated complex_ring Ac) SUBSET
            ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL; ALGEBRAIC_NUMBERS_SUBFIELD_OF; ALGEBRAIC_NUMBERS]);;

let RH_PRICE_DESCENT_EVENTUALLY_IN = prove
 (`!X. FINITE X /\ X SUBSET ring_carrier algebraic_numbers
       ==> eventually (\S. rh_price_descent_stage S /\
                           X SUBSET ring_carrier (rh_price_descent_field S))
                      rh_price_descent_net`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_PRICE_DESCENT_EVENTUALLY] THEN
  EXISTS_TAC `ii INSERT X:complex->bool` THEN
  ASM_SMT_TAC[rh_price_descent_stage; FINITE_INSERT; RH_PRICE_DESCENT_II;
              RH_PRICE_DESCENT_FIELD]);;

let RH_PRICE_DESCENT_MODEL = prove
 (`!Ac (u:(complex->bool)net).
        Ac SUBSET ring_carrier algebraic_numbers /\
        lib_tendsto (\x. x) u rh_price_descent_net
        ==> rh_price_model (subfield_generated complex_ring Ac)
              rh_price_descent_field u rh_price_descent_proj`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_DESCENT_ALGEBRAIC) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier (subfield_generated complex_ring Ac) /\
          y IN ring_carrier (subfield_generated complex_ring Ac)
          ==> eventually (\S. x IN ring_carrier (rh_price_descent_field S) /\
                              y IN ring_carrier (rh_price_descent_field S)) u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `lib_tendsto (\x. x) (u:(complex->bool)net) rh_price_descent_net` THEN
    REWRITE_TAC[lib_tendsto] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `{x:complex,y}` RH_PRICE_DESCENT_EVENTUALLY_IN) THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; EVENTUALLY_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_model; RH_PRICE_DESCENT_SFG_OPS;
              RH_PRICE_DESCENT_FIELD; rh_price_descent_proj] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; RING_0; RH_PRICE_DESCENT_FIELD];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[COND_ID];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; RING_1; RH_PRICE_DESCENT_FIELD];
    ALL_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:complex`; `y:complex`]) THEN
  ASM_SMT_TAC[IMP_CONJ; EVENTUALLY_MONO; RING_ADD; RING_MUL; RH_PRICE_DESCENT_FIELD]);;

let RH_PRICE_DESCENT_FINITE_GEN = prove
 (`!(k:A ring). number_field k
                ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
                        ring_carrier k SUBSET
                        ring_carrier (subfield_generated k b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FINITELY_GENERATED_EXTENSION o
    CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  REWRITE_TAC[finitely_generated_extension; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `b:A->bool` THEN ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL;
    SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET; SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET]);;

let RH_PRICE_DESCENT_GROWS = prove
 (`!Ac Kc (j:complex->complex).
        Ac SUBSET ring_carrier algebraic_numbers /\
        number_field (subfield_generated complex_ring Kc) /\
        ring_homomorphism (subfield_generated complex_ring Kc,
                           subfield_generated complex_ring Ac) j
        ==> eventually
              (\S. rh_price_descent_stage S /\
                   IMAGE j (ring_carrier (subfield_generated complex_ring Kc))
                   SUBSET ring_carrier (rh_price_descent_field S))
              rh_price_descent_net`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC o
    MATCH_MP RH_PRICE_DESCENT_FINITE_GEN) THEN
  SUBGOAL_THEN
   `IMAGE (j:complex->complex) (ring_carrier (subfield_generated complex_ring Kc))
    SUBSET ring_carrier (subfield_generated complex_ring (IMAGE j b))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated complex_ring Kc`;
                   `subfield_generated complex_ring Ac`; `j:complex->complex`;
                   `b:complex->bool`] SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
       FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
       RH_PRICE_DESCENT_SFG_OPS; CX_INJ];
      DISCH_TAC] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (j:complex->complex) (ring_carrier (subfield_generated
      (subfield_generated complex_ring Kc) b))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IMAGE_SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(SET_RULE `(s:complex->bool) = t ==> s SUBSET t`) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC `IMAGE (j:complex->complex) b` RH_PRICE_DESCENT_EVENTUALLY_IN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_PRICE_DESCENT_ALGEBRAIC];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; SUBSET_TRANS; SUBFIELD_GENERATED_MINIMAL;
              rh_price_descent_field; SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING]);;

let RH_PRICE_DESCENT_INCLUSION = prove
 (`!X Y. ring_carrier (subfield_generated complex_ring X) SUBSET
         ring_carrier (subfield_generated complex_ring Y)
         ==> ring_homomorphism (subfield_generated complex_ring X,
                                subfield_generated complex_ring Y) (\z. z)`,
  ASM_REWRITE_TAC[RING_HOMOMORPHISM; RH_PRICE_DESCENT_SFG_OPS; IMAGE_ID]);;

let RH_PRICE_DESCENT_ULTRA_FINITE = prove
 (`!(u:A net) (f:A->B) V.
        lib_ultrafilter u /\ FINITE V /\ eventually (\i. f i IN V) u
        ==> ?b. eventually (\i. f i = b) u`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter; EVENTUALLY_FALSE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `V:B->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_INSERT; LIB_ULTRAFILTER_EVENTUALLY_OR] THEN
  STRIP_TAC THENL [EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

let RH_PRICE_DESCENT_STABLE = prove
 (`!Ac (u:(complex->bool)net) (w:(complex->bool)->complex->bool) x.
        Ac SUBSET ring_carrier algebraic_numbers /\ lib_ultrafilter u /\
        lib_tendsto (\x. x) u rh_price_descent_net /\
        eventually (\S. w S IN tr_arith_fin_place (rh_price_descent_field S)) u /\
        x IN ring_carrier (subfield_generated complex_ring Ac)
        ==> ?b. eventually
                  (\S. tr_arith_fin_place_abv (rh_price_descent_field S) (w S)
                         (rh_price_descent_proj S x) = b) u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_DESCENT_ALGEBRAIC) THEN
  ABBREV_TAC `E = subfield_generated complex_ring {x:complex}` THEN
  SUBGOAL_THEN `number_field (E:complex ring) /\ x IN ring_carrier E`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_ALGEBRAIC; FIELD_COMPLEX_RING;
                RING_CHAR_COMPLEX_RING; FINITE_SING; IN_ALGEBRAIC_NUMBERS;
                SUBFIELD_GENERATED_INC; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_DESCENT_ULTRA_FINITE THEN
  EXISTS_TAC `{tr_arith_fin_place_abv (E:complex ring) P x | P | P IN tr_arith_fin_place E}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `x = Cx(&0)` THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{&0}` THEN
      ASM_SMT_TAC[FINITE_SING; RH_PRICE_DESCENT_SFG_OPS;
        ABSOLUTE_VALUE_0; TR_ARITH_FIN_PLACE_ABV];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `&1 INSERT IMAGE (\P. tr_arith_fin_place_abv (E:complex ring) P x)
                  {P | P IN tr_arith_fin_place E /\
                       ~(tr_arith_fin_place_abv E P x = &1)}` THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_IMAGE; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE;
                RH_PRICE_DESCENT_SFG_OPS; IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPEC `{x:complex}` RH_PRICE_DESCENT_EVENTUALLY_IN) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\S. rh_price_descent_stage S /\
                    (x:complex) IN ring_carrier (rh_price_descent_field S)) u`
  MP_TAC THENL
   [ASM_SMT_TAC[lib_tendsto]; ALL_TAC] THEN
  UNDISCH_TAC `eventually (\S. (w:(complex->bool)->complex->bool) S IN
                               tr_arith_fin_place (rh_price_descent_field S)) u` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `S:complex->bool` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_price_descent_proj; IN_ELIM_THM] THEN
  EXISTS_TAC `tr_arith_fin_place_comap (E:complex ring) (\z. z)
                ((w:(complex->bool)->complex->bool) S)` THEN
  SUBGOAL_THEN `ring_homomorphism (E:complex ring, rh_price_descent_field S) (\z. z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_price_descent_field; RH_PRICE_DESCENT_INCLUSION;
                SUBFIELD_GENERATED_MINIMAL; SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_COMAP_IN; RH_PRICE_DESCENT_FIELD];
    CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_COMAP; RH_PRICE_DESCENT_FIELD]]);;

let RH_PRICE_DESCENT_PROJ_IN = prove
 (`!S x. rh_price_descent_proj S x IN ring_carrier (rh_price_descent_field S)`,
  ASM_SMT_TAC[rh_price_descent_proj; RING_0; RH_PRICE_DESCENT_FIELD]);;

let RH_PRICE_DESCENT_SAMPLE_LIMIT = prove
 (`!Ac (u:(complex->bool)net) (H:(real^2)layout->(idx->complex)->real option)
    (Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option)
    Kc (j:complex->complex) v t
    (w:(complex->bool)->complex->bool) (av:(complex->bool)->complex->real)
    (pr:(complex->bool)->(real^2)layout->(idx->complex)->real option).
        Ac SUBSET ring_carrier algebraic_numbers /\ lib_ultrafilter u /\
        lib_tendsto (\x. x) u rh_price_descent_net /\
        rh_price_converges (subfield_generated complex_ring Ac) u
          rh_price_descent_proj Pf H /\
        ring_homomorphism (subfield_generated complex_ring Kc,
                           subfield_generated complex_ring Ac) j /\
        (!S. absolute_value (rh_price_descent_field S) (av S)) /\
        (!S. rh_price (rh_price_descent_field S) tr_tensor_flat_width
               (av S) (pr S)) /\
        eventually
          (\S. w S IN tr_arith_fin_place (rh_price_descent_field S) /\
               rh_cold_price_sample (rh_price_descent_field S) (Pf S)
                 (rh_price_descent_field S) (\x. x) t (w S) (av S) (pr S) /\
               (!x. x IN ring_carrier (subfield_generated complex_ring Kc)
                    ==> av S (rh_price_descent_proj S (j x)) =
                        tr_arith_fin_place_abv (subfield_generated complex_ring Kc)
                          v x rpow t)) u
        ==> ?avl Q. rh_cold_price_sample (subfield_generated complex_ring Ac) H
                      (subfield_generated complex_ring Kc) j t v avl Q /\
                    rh_price_converges (subfield_generated complex_ring Ac) u
                      rh_price_descent_proj pr Q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       LABEL_TAC "samp" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN `~trivial_limit (u:(complex->bool)net)` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
  SUBGOAL_THEN `field (subfield_generated complex_ring Ac)` ASSUME_TAC THENL
   [SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_DESCENT_MODEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Ac`; `rh_price_descent_field`;
                 `u:(complex->bool)net`; `rh_price_descent_proj`;
                 `av:(complex->bool)->complex->real`] RH_PRICE_MODEL_TRACK_OF_STABLE) THEN
  ASM_SIMP_TAC[RH_PRICE_DESCENT_FIELD; NUMBER_FIELD_IMP_FIELD] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_PRICE_DESCENT_STABLE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_MONO]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b rpow t` THEN
    USE_THEN "samp" MP_TAC THEN
    UNDISCH_TAC `eventually
                  (\S. tr_arith_fin_place_abv (rh_price_descent_field S)
                         ((w:(complex->bool)->complex->bool) S)
                         (rh_price_descent_proj S x) = b) u` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; rh_cold_price_sample; RH_PRICE_DESCENT_PROJ_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `avl:complex->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Ac`; `rh_price_descent_field`;
                 `u:(complex->bool)net`; `rh_price_descent_proj`;
                 `av:(complex->bool)->complex->real`; `avl:complex->real`;
                 `tr_tensor_flat_width`;
                 `pr:(complex->bool)->(real^2)layout->(idx->complex)->real option`]
         RH_PRICE_MODEL_PRICE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(real^2)layout->(idx->complex)->real option`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`avl:complex->real`;
                        `Q:(real^2)layout->(idx->complex)->real option`] THEN
  ASM_REWRITE_TAC[rh_cold_price_sample; rh_plane_price] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:complex->complex) x IN ring_carrier (subfield_generated complex_ring Ac)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_price_tracks]) THEN
    ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_HAPPENS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:complex->bool`,`:I`] RH_PRICE_LIMIT_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`u:(complex->bool)net`;
    `\S. (pr:(complex->bool)->(real^2)layout->(idx->complex)->real option) S L
           (\x. rh_price_descent_proj S ((TT:idx->complex) x))`;
    `\S. (Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option) S L
           (\x. rh_price_descent_proj S ((TT:idx->complex) x))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_price_converges];
    ASM_SMT_TAC[rh_price_converges];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Ac`; `u:(complex->bool)net`;
                 `rh_price_descent_proj`; `av:(complex->bool)->complex->real`;
                 `avl:complex->real`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `TT:idx->complex`] RH_PRICE_TRACKS_ALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  USE_THEN "samp" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; rh_cold_price_sample; RH_PRICE_DESCENT_PROJ_IN]);;

let RH_PRICE_DESCENT_STAGE_HOM = prove
 (`!Ac Kc (j:complex->complex) S.
        ring_homomorphism (subfield_generated complex_ring Kc,
                           subfield_generated complex_ring Ac) j /\
        IMAGE j (ring_carrier (subfield_generated complex_ring Kc)) SUBSET
        ring_carrier (rh_price_descent_field S)
        ==> ring_homomorphism (subfield_generated complex_ring Kc,
                               rh_price_descent_field S)
              (\x. rh_price_descent_proj S (j x)) /\
            !x. x IN ring_carrier (subfield_generated complex_ring Kc)
                ==> rh_price_descent_proj S (j x) = j x`,
  ASM_SIMP_TAC[rh_price_descent_proj; RING_HOMOMORPHISM; RH_PRICE_DESCENT_SFG_OPS;
    RH_PRICE_DESCENT_FIELD; SUBSET; FORALL_IN_IMAGE; RING_1; RING_ADD;
    RING_MUL]);;
