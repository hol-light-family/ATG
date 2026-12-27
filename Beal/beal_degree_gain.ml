(* ========================================================================= *)
(* Loads (the scaled monomials of observations z that a leg contains, with   *)
(* total penalty pen), their behaviour under pullback and under translation  *)
(* of the observations inside a closed leg (BEAL_DEG_LOAD_COMAP,             *)
(* _LOAD_TRANSLATE), the net penalty of scores s and gains g, data near the  *)
(* data of a scene, the leg beal_deg_scene_plus (the copies of a leg with    *)
(* the power legs of the errors), the diagonal matrices of the gains         *)
(* (beal_deg_scene_mat) and the bound of the price of a block acted on by    *)
(* them (BEAL_DEG_SCENE_NEAR_VAL_BOUND): n times the order of the one-copy   *)
(* body plus the error budget.                                               *)
(*                                                                           *)
(*   beal_deg_load L u M z pen         the leg M contains the scaled         *)
(*                                     monomials of z; pen is the penalty    *)
(*   beal_deg_net u s g j k            the net penalty of the scores s and   *)
(*                                     the gains g at line j                 *)
(*   beal_deg_scene_near L X u n C q w   the data w are near the data of the *)
(*                                     scene C: errors at most exp (-q)      *)
(*   beal_deg_scene_err L C n w r i    the error of w                        *)
(*   beal_deg_scene_plus L X u n C M w   the copies of the leg M with the    *)
(*                                     power legs of the errors              *)
(*   beal_deg_scene_factor L n g j k   the scalar of the gains of the        *)
(*                                     exponents k (a unit)                  *)
(*   beal_deg_scene_budget u J d h q   the lift error budget per copy        *)
(*   beal_deg_scene_mat L u J g n d    the tuple over J of the diagonal      *)
(*                                     matrices of the factors               *)
(* Theorems: BEAL_DEG_LOAD_COMAP, _LOAD_TRANSLATE, _LOAD_NET,                *)
(* BEAL_DEG_TAP_PI, BEAL_DEG_SCENE_COPIES_BASE,                              *)
(* BEAL_DEG_SCENE_NEAR_MEM_PLUS, _NEAR_PLUS_BOUND, _NEAR_VAL_BOUND.          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_block.ml: scenes, data, u:I->bool,     *)
(* J:M->bool, ixpow X n).                                                    *)
(* - Exponents are k:I->num and penalties are pen:(I->num)->real; neither is *)
(*   normalized (as for beal_deg_bonus). The definition of beal_deg_load     *)
(*   quantifies over ALL k:I->num; the monomial depends on k through its     *)
(*   values on u only. That pen is monotone is monotonicity for the order of *)
(*   the values ON u:                                                        *)
(*     !k k'. (!i. i IN u ==> k i <= k' i) ==> pen k <= pen k'               *)
(*   which contains that pen depends on k through its values on u only. The  *)
(*   statements without monotonicity (BEAL_DEG_LOAD_COMAP, _LOAD_NET) hold   *)
(*   for every pen and g.                                                    *)
(* - Scalar multiples and the products over i of the powers are written out  *)
(*   pointwise (ring_mul, ring_product over u, ring_pow), as in              *)
(*   Beal/beal_degree_degree_bound.ml.                                       *)
(* - The gains are g:M->(I->num)->real.                                      *)
(* - BEAL_DEG_TAP_PI: the index set is a finite set K:C->bool of any type    *)
(*   and the family of finite sets is Y:C->idx->bool; the assignments are    *)
(*   ixpi K Y with the coordinates ixapp K x i. (It is applied at            *)
(*   K = {r | r < n} in BEAL_DEG_SCENE_COPIES_BASE and at the inputs in      *)
(*   Beal/beal_degree_rear.ml.)                                              *)
(* - beal_deg_scene_factor has values in the units of the field: the product *)
(*   of the scalars beal_cone_pm_scl L (--(g j (k r))), with the statement   *)
(*   BEAL_DEG_SCENE_FACTOR (ring_unit).                                      *)
(* - beal_deg_scene_mat L u J g n d is the TUPLE in the product group        *)
(*   beal_deg_glt (beal_cone_pm_ring L) J (\j. beal_deg_keys n u (d j))      *)
(*   (tuples are EXTENSIONAL on J):                                          *)
(*   beal_deg_dias .. (\j m. beal_deg_scene_factor L n g j                   *)
(*   (beal_deg_parts n u m)); its component at j IN J is the diagonal matrix *)
(*   of the factors (BEAL_DEG_SCENE_MAT: it is in the carrier, so it can be  *)
(*   the argument A of BEAL_DEG_STAGE_DET; BEAL_DEG_LINES_ACT_DIA computes   *)
(*   the action). It takes the index set J.                                  *)
(* - beal_deg_scene_budget is a sum over J and u of                          *)
(*   beal_bose_cost (dist(d,h j)) q; it takes u and J.                       *)
(* - BEAL_DEG_LOAD_COMAP is proved without any typing hypothesis.            *)
(* - BEAL_DEG_LOAD_TRANSLATE, _LOAD_NET: the typing of the observations z, y *)
(*   is on u and X; X need not be finite.                                    *)
(* - BEAL_DEG_SCENE_NEAR_MEM_PLUS, _NEAR_PLUS_BOUND, _NEAR_VAL_BOUND: the    *)
(*   typing of the data w (beal_deg_data) is a hypothesis;                   *)
(*   beal_deg_scene_near itself is stated on ixpow X n, u, r < n.            *)
(* - Typing: BEAL_DEG_SCENE_PLUS (a leg), BEAL_DEG_SCENE_FACTOR (a unit),    *)
(*   BEAL_DEG_SCENE_MAT (in the carrier of the product group).               *)
(* Inputs: Beal/beal_degree_block.ml (scenes, copies, entry, block, stage);  *)
(* through it Beal/beal_degree_tensor.ml, Beal/beal_degree_power_body.ml     *)
(* (BEAL_CONE_BODY_WIRE_POWER, BEAL_CONE_BODY_FRAME_LE_PAY_SUM for           *)
(* BEAL_DEG_SCENE_NEAR_PLUS_BOUND), Beal/beal_bose_cost.ml (beal_bose_cost); *)
(* Beal/beal_cone.ml (the cost laws).                                        *)
(* Proofs. BEAL_DEG_SCENE_COPIES_BASE: from BEAL_DEG_TAP_PI with             *)
(* BEAL_CONE_BODY_COMAP_ADD, _COMAP_TAP and BEAL_CONE_CSUM_ADD.              *)
(* BEAL_DEG_LOAD_TRANSLATE: the observations z are replaced by y one input   *)
(* at a time, by induction on the set of the inputs already replaced, each   *)
(* step being the binomial theorem in one variable                           *)
(* (BEAL_DEG_LOAD_TRANSLATE_ONE, RING_BINOMIAL_THEOREM) with the             *)
(* monotonicity of the penalty and BEAL_CONE_PM_SHRINK_SCL. BEAL_DEG_TAP_PI: *)
(* views are extensional (RH_VIEW_EXT) and BEAL_CONE_BODY_VIEW_JOIN; it      *)
(* holds as stated, also at an empty index set and at empty Y i.             *)
(* BEAL_DEG_LOAD_NET: BEAL_CONE_PM_SHRINK both ways                          *)
(* (BEAL_DEG_LOAD_SHRINK_EQ).                                                *)
(* BEAL_DEG_SCENE_NEAR_MEM_PLUS: BEAL_DEG_LOAD_COMAP, _LOAD_TRANSLATE and    *)
(* _LOAD_NET at every copy, BEAL_CONE_LEG_PROD_MEM_SUM and the sum of sums   *)
(* of legs (BEAL_DEG_LOAD_LEG_SUM_ADD). BEAL_DEG_SCENE_NEAR_PLUS_BOUND:      *)
(* BEAL_CONE_BODY_WIRE_POWER, BEAL_CONE_BODY_FRAME_LE_PAY_SUM three times,   *)
(* then BEAL_DEG_SCENE_FRAME_ABSORB (the tap of the identity is absorbed by  *)
(* the copies of the base), which is BEAL_DEG_SCENE_FRAME_ABSORB_SUM over    *)
(* any legs and bodies, and BEAL_DEG_SCENE_ORD_COPIES.                       *)
(* BEAL_DEG_SCENE_NEAR_VAL_BOUND: from BEAL_DEG_SCENE_NEAR_MEM_PLUS and      *)
(* _NEAR_PLUS_BOUND with BEAL_DEG_STAGE_VAL_LE_ORD and                       *)
(* BEAL_DEG_LINES_ACT_DIA. Further lemmas: BEAL_DEG_LOAD_SUM_MEM,            *)
(* _LOAD_PRODUCT_SPLIT, _LOAD_PRODUCT_SPLIT_MUL (the two congruences of the  *)
(* step of BEAL_DEG_LOAD_TRANSLATE), _LOAD_RING_LEMMA, _LOAD_NUM_INT; the    *)
(* product of members of two legs is BEAL_DEG_LOAD_MUL_MEM_ADD of            *)
(* Beal/beal_degree_leg_sum.ml.                                              *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_block.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Loads.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* Loads: available scaled monomials; pen is the total penalty               *)
let beal_deg_load = new_definition
 `beal_deg_load (L:beal_pm) (u:I->bool) (M:beal_leg) (z:I->idx->A)
                (pen:(I->num)->real) <=>
    !k. (\x. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L (pen k))
               (ring_product (beal_cone_pm_ring L) u
                  (\i. ring_pow (beal_cone_pm_ring L) (z i x) (k i)))) IN M`;;

let BEAL_DEG_LOAD_COMAP = prove
 (`!(L:beal_pm) (Y:idx->bool) (u:I->bool) M z pen p.
        beal_deg_load L u M z pen
        ==> beal_deg_load L u (beal_cone_leg_comap L Y M p)
                          (\i y. z i (p y)) pen`,
  ASM_SMT_TAC[beal_deg_load; BEAL_CONE_LEG_MEM_COMAP]);;

(* A finite sum of members of a leg is a member                              *)
let BEAL_DEG_LOAD_SUM_MEM = prove
 (`!(L:beal_pm) X N (s:B->bool) f.
        beal_cone_price_model L /\ beal_cone_leg L X N /\ FINITE s /\
        (!m. m IN s ==> f m IN N)
        ==> (\x. ring_sum (beal_cone_pm_ring L) s (\m. f m x)) IN N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; BEAL_CONE_LEG_SUBMODULE;
      beal_cone_leg_submodule];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm)) ((f:B->idx->A) a x)
               (ring_sum (beal_cone_pm_ring L) s (\m. f m x))`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_LEG_CLAUSES) THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES]);;

(* One factor split off a finite product in a ring                           *)
let BEAL_DEG_LOAD_PRODUCT_SPLIT = prove
 (`!(r:A ring) (u:I->bool) a f.
        FINITE u /\ a IN u /\ f a IN ring_carrier r
        ==> ring_product r u f =
            ring_mul r (f a) (ring_product r (u DELETE a) f)`,
  SIMP_TAC[ring_product_delete]);;

(* Three identities of commutative rings used below                          *)
let BEAL_DEG_LOAD_RING_LEMMA = prove
 (`!(r:A ring) a c z d p.
        a IN ring_carrier r /\ c IN ring_carrier r /\ z IN ring_carrier r /\
        d IN ring_carrier r /\ p IN ring_carrier r
        ==> ring_mul r a (ring_mul r c (ring_mul r z d)) =
            ring_mul r (ring_mul r a z) (ring_mul r c d) /\
            ring_add r z (ring_sub r p z) = p /\
            ring_mul r a (ring_mul r z d) = ring_mul r (ring_mul r a d) z`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The natural numbers of the field are integral                             *)
let BEAL_DEG_LOAD_NUM_INT = prove
 (`!(L:beal_pm) (n:num).
        beal_cone_price_model L ==> ring_of_num (beal_cone_pm_ring (L:beal_pm)) n IN beal_cone_pm_int L`,
  ASM_SIMP_TAC[beal_cone_pm_int; IN_ELIM_THM; RING_OF_NUM;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM; BEAL_CONE_PM_ULTRA]);;

(* Translation of one variable: the binomial expansion of y^k around z (the  *)
(* one-variable case of BEAL_DEG_LOAD_TRANSLATE, with the other factors      *)
(* collected in A)                                                           *)
let BEAL_DEG_LOAD_TRANSLATE_ONE = prove
 (`!(L:beal_pm) X N E A y z (k:num).
        beal_cone_price_model L /\ beal_cone_leg L X N /\
        beal_cone_leg L X E /\ beal_cone_leg_closed L X E /\
        beal_cone_leg_add L X N E = N /\
        (!x. x IN X
             ==> A x IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\ y x IN ring_carrier
                 (beal_cone_pm_ring (L:beal_pm)) /\
                 z x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
        (\x. ring_sub (beal_cone_pm_ring (L:beal_pm)) (y x) (z x)) IN E /\
        (!m. m <= k
             ==> (\x. ring_mul (beal_cone_pm_ring (L:beal_pm)) (A x) (ring_pow (beal_cone_pm_ring
                 (L:beal_pm)) (z x) m)) IN N)
        ==> (\x. ring_mul (beal_cone_pm_ring (L:beal_pm)) (A x) (ring_pow (beal_cone_pm_ring
            (L:beal_pm)) (y x) k)) IN N`,
  REPEAT GEN_TAC THEN INTRO_TAC "pm legN legE cl abs ty sub hyp" THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_sum (beal_cone_pm_ring (L:beal_pm)) (0..k)
       (\m. ring_mul (beal_cone_pm_ring L)
              (ring_mul (beal_cone_pm_ring L) ((A:idx->A) x)
                 (ring_pow (beal_cone_pm_ring L) ((z:idx->A) x) m))
              (ring_mul (beal_cone_pm_ring L)
                 (ring_of_num (beal_cone_pm_ring L) (binom(k,m)))
                 (ring_pow (beal_cone_pm_ring L)
                    (ring_sub (beal_cone_pm_ring L) ((y:idx->A) x) (z x))
                    (k - m))))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_LOAD_SUM_MEM THEN EXISTS_TAC `X:idx->bool` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "abs" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC BEAL_DEG_LOAD_MUL_MEM_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_CONE_PM_SMUL_MEM THEN ASM_SMT_TAC[BEAL_CONE_LEG_SUBMODULE;
      BEAL_DEG_LOAD_NUM_INT; BEAL_CONE_LEG_CLOSED_POW_MEM];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REMOVE_THEN "ty" (MP_TAC o SPEC `x:idx`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `k:num`; `(z:idx->A) x`;
    `ring_sub (beal_cone_pm_ring (L:beal_pm)) ((y:idx->A) x) (z x)`]
   RING_BINOMIAL_THEOREM) THEN
  ASM_SIMP_TAC[RING_SUB; BEAL_DEG_LOAD_RING_LEMMA] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_SUB];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[BEAL_DEG_LOAD_RING_LEMMA; RING_OF_NUM; RING_POW; RING_SUB]);;

(* A scalar times a finite product: one factor is split off and the other    *)
(* factors are replaced by equal ones                                        *)
let BEAL_DEG_LOAD_PRODUCT_SPLIT_MUL = prove
 (`!(r:A ring) (u:I->bool) a f g c t.
        FINITE u /\ a IN u /\ c IN ring_carrier r /\ t IN ring_carrier r /\
        f a = t /\ (!i. i IN u /\ ~(i = a) ==> f i = g i)
        ==> ring_mul r c (ring_product r u f) =
            ring_mul r (ring_mul r c (ring_product r (u DELETE a) g)) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_LOAD_PRODUCT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_product r (u DELETE (a:I)) (f:I->A) = ring_product r (u DELETE a) g`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) c (ring_mul r t p) = ring_mul r (ring_mul r c p) t`) THEN
  ASM_REWRITE_TAC[RING_PRODUCT]);;

let BEAL_DEG_LOAD_TRANSLATE = prove
 (`!(L:beal_pm) X (u:I->bool) M z pen E y.
        beal_cone_price_model L /\ FINITE u /\
        beal_cone_leg L X M /\ beal_cone_leg L X E /\
        (!i x. i IN u /\ x IN X
               ==> z i x IN ring_carrier (beal_cone_pm_ring L) /\
                   y i x IN ring_carrier (beal_cone_pm_ring L)) /\
        beal_deg_load L u M z pen /\
        (!k k'. (!i. i IN u ==> k i <= k' i) ==> pen k <= pen k') /\
        beal_cone_leg_closed L X E /\
        (!i. i IN u
             ==> (\x. ring_sub (beal_cone_pm_ring L) (y i x) (z i x)) IN E)
        ==> beal_deg_load L u (beal_cone_leg_add L X M E) y pen`,
  REPEAT GEN_TAC THEN INTRO_TAC "pm fin legM legE ty load mono cl sub" THEN
  ABBREV_TAC `N = beal_cone_leg_add (L:beal_pm) X M E` THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X N /\ beal_cone_leg_add L X N E = N /\
    M SUBSET N`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_ADD; BEAL_CONE_LEG_ADD_ASSOC; BEAL_CONE_LEG_LE_ADD_LEFT;
     beal_cone_leg_closed];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. FINITE v
        ==> v SUBSET (u:I->bool)
            ==> !k. (\x. ring_mul (beal_cone_pm_ring (L:beal_pm))
                           (beal_cone_pm_scl L (pen k))
                           (ring_product (beal_cone_pm_ring L) u
                              (\i. ring_pow (beal_cone_pm_ring L)
                                     (if i IN v then (y:I->idx->A) i x
                                      else z i x) (k i)))) IN N`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_SUBSET] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[beal_deg_load]) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:I`; `v:I->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ih") THEN
    X_GEN_TAC `k:I->num` THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_pm`; `X:idx->bool`;
      `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
         (ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L (pen (k:I->num)))
            (ring_product (beal_cone_pm_ring L) (u DELETE a)
               (\i. ring_pow (beal_cone_pm_ring L)
                      (if i IN v then (y:I->idx->A) i x else z i x) (k i))))
         (ring_pow (beal_cone_pm_ring L) (y a x) (k a))`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_DEG_LOAD_TRANSLATE_ONE THEN
      MAP_EVERY EXISTS_TAC
       [`X:idx->bool`; `E:(idx->A)->bool`; `(z:I->idx->A) a`] THEN
      ASM_SIMP_TAC[RING_MUL; BEAL_CONE_PM_SCL; RING_PRODUCT] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
      MAP_EVERY EXISTS_TAC
       [`L:beal_pm`; `X:idx->bool`;
        `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
            (beal_cone_pm_scl L (pen (k:I->num)))
            (ring_product (beal_cone_pm_ring L) u
               (\i. ring_pow (beal_cone_pm_ring L)
                      (if i IN v then (y:I->idx->A) i x else z i x)
                      (if i = a then m else k i)))`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_CONE_PM_SHRINK_SCL THEN
        MAP_EVERY EXISTS_TAC
         [`X:idx->bool`; `(pen:(I->num)->real) (\i. if i = a then m else k i)`] THEN
        ASM_SMT_TAC[RING_PRODUCT; BEAL_CONE_LEG_SUBMODULE];
        ASM_SMT_TAC[BEAL_DEG_LOAD_PRODUCT_SPLIT_MUL; RING_POW; BEAL_CONE_PM_SCL]];
      ASM_SMT_TAC[BEAL_DEG_LOAD_PRODUCT_SPLIT_MUL; RING_POW; BEAL_CONE_PM_SCL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u:I->bool`) THEN
  ASM_SIMP_TAC[SUBSET_REFL; beal_deg_load] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `k:I->num` THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[]);;

(* The net penalty of the scores s and the gains g at line j                 *)
let beal_deg_net = new_definition
 `beal_deg_net (u:I->bool) (s:I->M->real) (g:M->(I->num)->real) (j:M)
               (k:I->num) =
    sum u (\i. &(k i) * s i j) - g j k`;;

(* Scalars of equal absolute value give the same members of a leg            *)
let BEAL_DEG_LOAD_SHRINK_EQ = prove
 (`!(L:beal_pm) X M f h a b.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        a IN ring_carrier (beal_cone_pm_ring L) /\
        b IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L a = beal_cone_pm_av L b /\
        (!x. x IN X
             ==> f x IN ring_carrier (beal_cone_pm_ring L) /\
                 h x = ring_mul (beal_cone_pm_ring L) b (f x))
        ==> ((\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M <=> h IN M)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(\x. ring_mul (beal_cone_pm_ring (L:beal_pm)) b ((f:idx->A) x)) IN M` THEN
  CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PM_SHRINK THEN
    MAP_EVERY EXISTS_TAC [`X:idx->bool`; `a:A`];
    MATCH_MP_TAC BEAL_CONE_PM_SHRINK THEN
    MAP_EVERY EXISTS_TAC [`X:idx->bool`; `b:A`];
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_pm`; `X:idx->bool`;
      `\x. ring_mul (beal_cone_pm_ring (L:beal_pm)) b ((f:idx->A) x)`];
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
    MAP_EVERY EXISTS_TAC [`L:beal_pm`; `X:idx->bool`; `h:idx->A`]] THEN
  ASM_SIMP_TAC[REAL_LE_REFL; BEAL_CONE_LEG_SUBMODULE]);;

let BEAL_DEG_LOAD_NET = prove
 (`!(L:beal_pm) X (u:I->bool) M z (s:I->M->real) g j.
        beal_cone_price_model L /\ FINITE u /\ beal_cone_leg L X M /\
        (!i x. i IN u /\ x IN X
               ==> z i x IN ring_carrier (beal_cone_pm_ring L))
        ==> (beal_deg_load L u M z (beal_deg_net u s g j) <=>
             !k. (\x. ring_mul (beal_cone_pm_ring L)
                        (beal_cone_pm_scl L (--(g j k)))
                        (ring_product (beal_cone_pm_ring L) u
                           (\i. ring_pow (beal_cone_pm_ring L)
                                  (ring_mul (beal_cone_pm_ring L)
                                     (beal_cone_pm_scl L (s i j)) (z i x))
                                  (k i)))) IN M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_load] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `k:I->num` THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  ABBREV_TAC
   `Q = ring_product (beal_cone_pm_ring (L:beal_pm)) (u:I->bool)
          (\i. ring_pow (beal_cone_pm_ring L)
                 (beal_cone_pm_scl L ((s:I->M->real) i j)) (k i))` THEN
  SUBGOAL_THEN `(Q:A) IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_LOAD_SHRINK_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`X:idx->bool`;
    `ring_mul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_pm_scl L (--((g:M->(I->num)->real) j k))) (Q:A)`] THEN
  ASM_SIMP_TAC[RING_MUL; BEAL_CONE_PM_SCL; RING_PRODUCT] THEN CONJ_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; BEAL_CONE_PM_SCL; ABSOLUTE_VALUE_RING_PRODUCT; RING_POW;
      ABSOLUTE_VALUE_POW; BEAL_CONE_PM_AV_SCL; GSYM REAL_EXP_N; GSYM REAL_EXP_SUM;
      GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[beal_deg_net; REAL_MUL_RNEG; SUM_NEG] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_product (beal_cone_pm_ring (L:beal_pm)) (u:I->bool)
      (\i. ring_pow (beal_cone_pm_ring L)
             (ring_mul (beal_cone_pm_ring L)
                (beal_cone_pm_scl L ((s:I->M->real) i j))
                ((z:I->idx->A) i x)) (k i)) =
    ring_mul (beal_cone_pm_ring L) Q
      (ring_product (beal_cone_pm_ring L) u
         (\i. ring_pow (beal_cone_pm_ring L) (z i x) (k i)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_MUL; RING_POW; BEAL_CONE_PM_SCL; RING_PRODUCT_EQ;
      RING_MUL_POW];
    ASM_SIMP_TAC[RING_MUL_ASSOC; BEAL_CONE_PM_SCL; RING_PRODUCT]]);;

(* The taps of the coordinates sum to the tap of the identity                *)
let BEAL_DEG_TAP_PI = prove
 (`!(L:beal_pm) (K:C->bool) Y d.
        beal_cone_price_model L /\ FINITE K /\ (!i. i IN K ==> FINITE (Y i))
        ==> beal_cone_body_sum L (ixpi K Y) K
              (\i. beal_cone_body_tap L (ixpi K Y) d (\x. ixapp K x i)) =
            beal_cone_body_tap L (ixpi K Y) d (\x:idx. x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_body_tap; GSYM BEAL_CONE_BODY_VIEW_JOIN;
    TR_BASIC_FINITE_IXPI; RH_VIEW_REL_COPY] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY; TR_BASIC_IXPI_EXT]);;

(* ------------------------------------------------------------------------- *)
(* Data near the data of a scene.                                            *)
(* ------------------------------------------------------------------------- *)

(* Data near the data of a scene: all the lifts; error coordinatewise at     *)
(* most exp (-q)                                                             *)
let beal_deg_scene_near = new_definition
 `beal_deg_scene_near (L:beal_pm) (X:idx->bool) (u:I->bool) (n:num)
                      (C:beal_scene) (q:real) (w:idx->I->num->A) <=>
    !x i r. x IN ixpow X n /\ i IN u /\ r < n
            ==> beal_cone_pm_av L
                  (ring_sub (beal_cone_pm_ring L) (w x i r)
                     (beal_deg_scene_z C i (ixapp {r:num | r < n} x r))) <=
                exp(--q)`;;

let beal_deg_scene_err = new_definition
 `beal_deg_scene_err (L:beal_pm) (C:beal_scene) (n:num) (w:idx->I->num->A)
                     (r:num) (i:I) =
    \x:idx. ring_sub (beal_cone_pm_ring L) (w x i r)
              (beal_deg_scene_z C i (ixapp {r:num | r < n} x r))`;;

let BEAL_DEG_SCENE_COPIES_BASE = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_deg_copies L X (beal_deg_scene_base L X C) n =
            beal_cone_body_add L (ixpow X n)
              (beal_deg_copies L X (beal_deg_scene_c C) n)
              (beal_cone_body_tap L (ixpow X n) (beal_deg_scene_d C)
                                  (\x:idx. x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_cone_body (L:beal_pm) X (beal_deg_scene_c (C:beal_scene))`
  ASSUME_TAC THENL [ASM_SMT_TAC[beal_deg_scene]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `{r:num | r < n}`; `\r:num. (X:idx->bool)`;
    `beal_deg_scene_d (C:beal_scene)`] BEAL_DEG_TAP_PI) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_deg_copies; beal_deg_scene_base; beal_cone_body_sum] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `ixpow (X:idx->bool) n`]
    BEAL_CONE_BODY_MONOID) THEN
  ASM_REWRITE_TAC[beal_cone_body_monoid] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand)
      (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_CONE_CSUM_ADD) th) o
      rand o snd)) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAP; TR_BASIC_FINITE_IXPOW; BEAL_CONE_BODY_COMAP;
     TR_TENSOR_PRICE_POWER_IXPOW_APP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_CONE_CSUM_EQ)) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_TAP;
    TR_TENSOR_PRICE_POWER_IXPOW_APP; BEAL_CONE_BODY_COMAP_TAP; TR_BASIC_FINITE_IXPOW]);;

(* The copies of a leg with the power legs of the errors                     *)
let beal_deg_scene_plus = new_definition
 `beal_deg_scene_plus (L:beal_pm) (X:idx->bool) (u:I->bool) (n:num)
                      (C:beal_scene) (M:beal_leg) (w:idx->I->num->A) =
    beal_cone_leg_add L (ixpow X n) (beal_deg_copies_leg L X M n)
      (beal_cone_leg_sum L (ixpow X n) {r:num | r < n}
         (\r. beal_cone_leg_sum L (ixpow X n) u
                (\i. beal_cone_leg_power L (ixpow X n)
                       (beal_deg_scene_err L C n w r i))))`;;

(* Typing of beal_deg_scene_plus: a leg on ixpow X n                         *)
let BEAL_DEG_SCENE_PLUS = prove
 (`!(L:beal_pm) X (u:I->bool) (n:num) (C:beal_scene) M w.
        beal_cone_price_model L /\ FINITE X /\ FINITE u /\ beal_cone_leg L X M
        ==> beal_cone_leg L (ixpow X n) (beal_deg_scene_plus L X u n C M w)`,
  ASM_SMT_TAC[beal_deg_scene_plus; BEAL_CONE_LEG_ADD; BEAL_DEG_COPIES_LEG; BEAL_CONE_LEG_SUM;
    FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; TR_BASIC_FINITE_IXPOW]);;

(* The scalar of the gains of the exponents k (a unit)                       *)
let beal_deg_scene_factor = new_definition
 `beal_deg_scene_factor (L:beal_pm) (n:num) (g:M->(I->num)->real) (j:M)
                        (k:num->I->num) =
    ring_product (beal_cone_pm_ring L) {r:num | r < n}
      (\r. beal_cone_pm_scl L (--(g j (k r))))`;;

(* Typing of beal_deg_scene_factor: a unit                                   *)
let BEAL_DEG_SCENE_FACTOR = prove
 (`!(L:beal_pm) (n:num) (g:M->(I->num)->real) j k.
        beal_cone_price_model L
        ==> ring_unit (beal_cone_pm_ring L) (beal_deg_scene_factor L n g j k)`,
  ASM_SMT_TAC[beal_deg_scene_factor; RING_UNIT_PRODUCT; FINITE_NUMSEG_LT; BEAL_CONE_PM_FIELD;
    FIELD_UNIT; BEAL_CONE_PM_SCL_NE_ZERO]);;

(* A finite sum of sums of legs is the sum of the two sums                   *)
let BEAL_DEG_LOAD_LEG_SUM_ADD = prove
 (`!(L:beal_pm) X (s:B->bool) A B'.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (A i) /\ beal_cone_leg L X (B' i))
        ==> beal_cone_leg_sum L X s
              (\i. beal_cone_leg_add L X (A i) (B' i)) =
            beal_cone_leg_add L X (beal_cone_leg_sum L X s A)
                                  (beal_cone_leg_sum L X s B')`,
  ASM_SMT_TAC[beal_cone_leg_sum; BEAL_CONE_LEG_MONOID; beal_cone_leg_monoid; BEAL_CONE_CSUM_ADD]);;

let BEAL_DEG_SCENE_NEAR_MEM_PLUS = prove
 (`!(L:beal_pm) X (u:I->bool) (n:num) (C:beal_scene) (s:I->M->real) g q w j
    M k.
        beal_cone_price_model L /\ FINITE X /\ FINITE u /\
        beal_deg_scene L X u C /\ beal_deg_data L X u n w /\
        beal_cone_leg L X M /\
        beal_deg_scene_near L X u n C q w /\ &0 < q /\
        beal_deg_load L u M (beal_deg_scene_z C) (beal_deg_net u s g j) /\
        (!k k'. (!i. i IN u ==> k i <= k' i)
                ==> beal_deg_net u s g j k <= beal_deg_net u s g j k')
        ==> (\x. ring_mul (beal_cone_pm_ring L)
                   (beal_deg_scene_factor L n g j k)
                   (beal_deg_entry L n u s j w k x)) IN
            beal_deg_scene_plus L X u n C M w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixpow (X:idx->bool) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:num. r < n
            ==> beal_cone_leg (L:beal_pm) (ixpow X n)
                  (beal_cone_leg_comap L (ixpow X n) M
                     (\x. ixapp {r:num | r < n} x r)) /\
                beal_cone_leg L (ixpow X n)
                  (beal_cone_leg_sum L (ixpow X n) (u:I->bool)
                     (\i. beal_cone_leg_power L (ixpow X n)
                            (beal_deg_scene_err L (C:beal_scene) n w r i))) /\
                beal_cone_leg_closed L (ixpow X n)
                  (beal_cone_leg_sum L (ixpow X n) u
                     (\i. beal_cone_leg_power L (ixpow X n)
                            (beal_deg_scene_err L C n w r i)))`
  (LABEL_TAC "ty") THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_COMAP; TR_TENSOR_PRICE_POWER_IXPOW_APP; BEAL_CONE_LEG_SUM;
      BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_CLOSED_SUM; BEAL_CONE_LEG_CLOSED_POWER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_deg_scene_plus; beal_deg_copies_leg; beal_deg_scene_factor; beal_deg_entry;
    GSYM RING_PRODUCT_MUL; GSYM BEAL_DEG_LOAD_LEG_SUM_ADD; FINITE_NUMSEG_LT; IN_ELIM_THM;
    BEAL_CONE_PM_SCL; RING_PRODUCT] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_PROD_MEM_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_CONE_LEG_ADD] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REMOVE_THEN "ty" (MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN SPEC_TAC(`(k:num->I->num) r`,`kr:I->num`) THEN
  W(fun (_,w) -> MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow (X:idx->bool) n`; `u:I->bool`; rand(snd(dest_forall w));
    `\(i:I) (x:idx). (w:idx->I->num->A) x i r`; `s:I->M->real`;
    `g:M->(I->num)->real`; `j:M`] BEAL_DEG_LOAD_NET)) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_ADD] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_deg_data]) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_DEG_LOAD_TRANSLATE THEN
  EXISTS_TAC
   `\(i:I) (y:idx).
       beal_deg_scene_z (C:beal_scene) i (ixapp {r:num | r < n} y r):A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_deg_data; BEAL_DEG_SCENE_INT; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ASM_SMT_TAC[BEAL_DEG_LOAD_COMAP];
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM beal_deg_scene_err] THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `(ixpow (X:idx->bool) n)`; `u:I->bool`;
      `\i:I. beal_cone_leg_power (L:beal_pm) (ixpow (X:idx->bool) n)
               (beal_deg_scene_err L (C:beal_scene) n w r i)`; `i:I`]
     BEAL_CONE_LEG_SINGLE_LE_SUM) THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_POWER; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_MEM_POWER THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_deg_scene_err; beal_cone_pm_int; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_SUB; beal_deg_data; BEAL_DEG_SCENE_INT;
      TR_TENSOR_PRICE_POWER_IXPOW_APP; REAL_LE_TRANS; beal_deg_scene_near;
      REAL_EXP_0; REAL_EXP_MONO_LE]]);;

(* The lift error budget per copy                                            *)
let beal_deg_scene_budget = new_definition
 `beal_deg_scene_budget (u:I->bool) (J:M->bool) (d:real^2) (h:M->real^2)
                        (q:real) =
    sum J (\j. sum u (\i. beal_bose_cost (dist(d,h j)) q))`;;

(* The frame inequality of the errors against the tap of the identity,       *)
(* applied to a separated body that contains that tap (a step of the proof   *)
(* of BEAL_DEG_SCENE_NEAR_PLUS_BOUND)                                        *)
let BEAL_DEG_SCENE_FRAME_ABSORB = prove
 (`!(L:beal_pm) Y cc tt sc s3 cost.
        beal_cone_price_model L /\ FINITE Y /\ ~(Y = {}) /\
        beal_cone_body L Y cc /\ beal_cone_body L Y tt /\
        beal_cone_body L Y sc /\ beal_cone_body L Y s3 /\
        beal_cone_body_add L Y tt tt = tt /\
        beal_cone_body_sep L Y
          (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt) sc) /\
        beal_cone_body_frame_le L Y (beal_cone_body_add L Y tt s3) tt cost
        ==> beal_cone_body_ord L Y
              (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt)
                 (beal_cone_body_add L Y sc s3)) <=
            beal_cone_body_ord L Y
              (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt) sc) +
            cost`,
  ASM_SMT_TAC[beal_cone_body_frame_le; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP_ID;
    BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_SEPARATION_ADD_RCOMM]);;

(* The frame inequalities of the legs E r i against a body tt that the       *)
(* context absorbs, summed over the lines j with the legs at the sites h j   *)
let BEAL_DEG_SCENE_FRAME_ABSORB_SUM = prove
 (`!(L:beal_pm) Y (J:M->bool) (K:num->bool) (u:I->bool) cc tt N E h c b.
        beal_cone_price_model L /\ FINITE Y /\ ~(Y = {}) /\
        FINITE J /\ FINITE K /\ FINITE u /\
        beal_cone_body L Y cc /\ beal_cone_body L Y tt /\
        beal_cone_body_add L Y tt tt = tt /\
        (!j. j IN J ==> beal_cone_leg L Y (N j)) /\
        (!r i. r IN K /\ i IN u ==> beal_cone_leg L Y (E r i)) /\
        (!j r i. j IN J /\ r IN K /\ i IN u
                 ==> beal_cone_body_frame_le L Y
                       (beal_cone_body_add L Y tt
                          (beal_cone_leg_at_site L Y (E r i) (h j))) tt (c j)) /\
        beal_cone_body_sep L Y
          (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt)
             (beal_cone_body_sum L Y J
                (\j. beal_cone_leg_at_site L Y (N j) (h j)))) /\
        beal_cone_body_ord L Y
          (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt)
             (beal_cone_body_sum L Y J
                (\j. beal_cone_leg_at_site L Y (N j) (h j)))) +
        sum J (\j. sum K (\r. sum u (\i. c j))) <= b
        ==> beal_cone_body_ord L Y
              (beal_cone_body_add L Y (beal_cone_body_add L Y cc tt)
                 (beal_cone_body_sum L Y J
                    (\j. beal_cone_leg_at_site L Y
                           (beal_cone_leg_add L Y (N j)
                              (beal_cone_leg_sum L Y K
                                 (\r. beal_cone_leg_sum L Y u (\i. E r i))))
                           (h j)))) <= b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pm finY ne finJ finK finu cc tt idem legN legE fr sep le" THEN
  USE_THEN "le" (MATCH_MP_TAC o MATCH_MP
   (REAL_ARITH `a <= b ==> x <= a ==> x <= b`)) THEN
  SUBGOAL_THEN
   `!r. r IN K
        ==> beal_cone_leg (L:beal_pm) Y
              (beal_cone_leg_sum L Y (u:I->bool) (\i. E (r:num) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_SUM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum (L:beal_pm) Y (J:M->bool)
      (\j. beal_cone_leg_at_site L Y
             (beal_cone_leg_add L Y (N j)
                (beal_cone_leg_sum L Y (K:num->bool)
                   (\r. beal_cone_leg_sum L Y (u:I->bool) (\i. E r i))))
             (h j)) =
    beal_cone_body_add L Y
      (beal_cone_body_sum L Y J (\j. beal_cone_leg_at_site L Y (N j) (h j)))
      (beal_cone_body_sum L Y J
         (\j. beal_cone_body_sum L Y K
                (\r. beal_cone_body_sum L Y u
                       (\i. beal_cone_leg_at_site L Y (E r i) (h j)))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_CONE_BACK_SUM_ADD; BEAL_CONE_LIMIT_SUM_BODY;
                 BEAL_CONE_LEG_AT_SITE] THEN
    MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:M` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_AT_SITE_ADD; BEAL_CONE_LEG_PLACE_SUM;
                 BEAL_CONE_LEG_SUM] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_PLACE_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_SCENE_FRAME_ABSORB; BEAL_CONE_LIMIT_SUM_BODY;
    BEAL_CONE_BODY_FRAME_LE_PAY_SUM; BEAL_CONE_LEG_AT_SITE]);;

let BEAL_DEG_SCENE_NEAR_PLUS_BOUND = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (n:num) (C:beal_scene) q w M.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\
        beal_deg_scene L X u C /\ beal_deg_data L X u n w /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        beal_deg_scene_near L X u n C q w /\ &0 < q
        ==> beal_cone_body_ord L (ixpow X n)
              (beal_cone_body_add L (ixpow X n)
                 (beal_deg_copies L X (beal_deg_scene_base L X C) n)
                 (beal_cone_body_sum L (ixpow X n) J
                    (\j. beal_cone_leg_at_site L (ixpow X n)
                           (beal_deg_scene_plus L X u n C (M j) w)
                           (beal_deg_scene_h C j)))) <=
            &n * (beal_cone_body_ord L X (beal_deg_scene_body L X J C M) +
                  beal_deg_scene_budget u J (beal_deg_scene_d C)
                                        (beal_deg_scene_h C) q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixpow (X:idx->bool) n) /\ ~(ixpow X n = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_IXPOW_NONEMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_SCENE_C) THEN
  ASM_SIMP_TAC[REAL_ADD_LDISTRIB; beal_deg_scene_plus; GSYM BEAL_DEG_SCENE_ORD_COPIES] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_SCENE_COPIES_SEP) THEN
  ASM_SIMP_TAC[BEAL_DEG_SCENE_COPIES_BASE] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_DEG_SCENE_FRAME_ABSORB_SUM THEN
  EXISTS_TAC
   `\j:M. beal_bose_cost
            (dist(beal_deg_scene_d (C:beal_scene),beal_deg_scene_h C j)) q` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_CONE_BODY_TAP;
               BEAL_CONE_BODY_TAP_ADD_SELF; BEAL_DEG_COPIES; BEAL_DEG_COPIES_LEG;
               BEAL_CONE_LEG_POWER] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_WIRE_POWER THEN
    ASM_SMT_TAC[beal_deg_scene_err; RING_SUB; beal_deg_data; BEAL_DEG_SCENE_INT;
      TR_TENSOR_PRICE_POWER_IXPOW_APP; beal_deg_scene_near];
    ASM_SMT_TAC[BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_ADD; BEAL_DEG_COPIES;
      BEAL_CONE_BODY_TAP; BEAL_CONE_LIMIT_SUM_BODY];
    ASM_SIMP_TAC[beal_deg_scene_budget; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; SUM_LMUL;
      REAL_LE_REFL]]);;

(* The tuple over J of the diagonal matrices of the factors                  *)
let beal_deg_scene_mat = new_definition
 `beal_deg_scene_mat (L:beal_pm) (u:I->bool) (J:M->bool)
                     (g:M->(I->num)->real) (n:num) (d:M->I->num) =
    beal_deg_dias (beal_cone_pm_ring L) J (\j. beal_deg_keys n u (d j))
      (\j m. beal_deg_scene_factor L n g j (beal_deg_parts n u m))`;;

(* Typing of beal_deg_scene_mat: in the carrier of the product group         *)
let BEAL_DEG_SCENE_MAT = prove
 (`!(L:beal_pm) (u:I->bool) (J:M->bool) g (n:num) d.
        beal_cone_price_model L /\ FINITE u
        ==> beal_deg_scene_mat L u J g n d IN
            group_carrier (beal_deg_glt (beal_cone_pm_ring L) J
                             (\j. beal_deg_keys n u (d j)))`,
  ASM_SMT_TAC[beal_deg_scene_mat; BEAL_DEG_DIAS; BEAL_CONE_PM_FIELD; BEAL_DEG_KEYS_FINITE;
    BEAL_DEG_SCENE_FACTOR]);;

let BEAL_DEG_SCENE_NEAR_VAL_BOUND = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (n:num) (C:beal_scene) s g q w M d.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\
        beal_deg_scene L X u C /\ beal_deg_data L X u n w /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        beal_deg_scene_near L X u n C q w /\ &0 < q /\
        (!j. j IN J
             ==> beal_deg_load L u (M j) (beal_deg_scene_z C)
                               (beal_deg_net u s g j)) /\
        (!j k k'. j IN J /\ (!i. i IN u ==> k i <= k' i)
                  ==> beal_deg_net u s g j k <= beal_deg_net u s g j k')
        ==> rh_bot_le
              (beal_deg_stage_val L (ixpow X n) J
                 (\j. beal_deg_keys n u (d j))
                 (beal_deg_scene_stage L X C n)
                 (beal_deg_lines_act L (\j. beal_deg_keys n u (d j))
                    (beal_deg_block L n u s d w)
                    (beal_deg_scene_mat L u J g n d)))
              (SOME (&n * (beal_cone_body_ord L X
                             (beal_deg_scene_body L X J C M) +
                           beal_deg_scene_budget u J (beal_deg_scene_d C)
                                                 (beal_deg_scene_h C) q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_SCENE_NEAR_PLUS_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[RH_BOT_LE_TRANS; RH_BOT_LE]
   `rh_bot_le v (SOME a) ==> a <= b ==> rh_bot_le v (SOME b)`) THEN
  REWRITE_TAC[GSYM(SPEC_ALL BEAL_DEG_SCENE_STAGE_H)] THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_LE_ORD THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_IXPOW_NONEMPTY;
               BEAL_DEG_KEYS_FINITE; BEAL_DEG_LINES_ACT; BEAL_DEG_SCENE_PLUS;
               BEAL_DEG_SCENE_STAGE; BEAL_DEG_COPIES; BEAL_DEG_SCENE_BASE;
               BEAL_DEG_SCENE_STAGE_GEN; BEAL_DEG_SCENE_COPIES_SEP] THEN
  MAP_EVERY X_GEN_TAC [`j:M`; `m:idx`] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `ixpow (X:idx->bool) n`;
    `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
               (beal_deg_scene_factor L n (g:M->(I->num)->real) j
                  (beal_deg_parts n (u:I->bool) m))
               (beal_deg_entry L n u (s:I->M->real) j w
                  (beal_deg_parts n u m) x)`] THEN
  ASM_SIMP_TAC[BEAL_DEG_SCENE_PLUS; BEAL_DEG_SCENE_NEAR_MEM_PLUS] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[beal_deg_scene_mat] THEN
  ASM_SIMP_TAC[BEAL_DEG_LINES_ACT_DIA; BEAL_DEG_KEYS_FINITE; BEAL_DEG_BLOCK;
    BEAL_DEG_SCENE_FACTOR] THEN REWRITE_TAC[beal_deg_block]);;

type_invention_error := false;;
