(* ========================================================================= *)
(* Candidate data for constructing a pricing system. A frame has the prices  *)
(* C and W, the base place and a set of laboratories at the base place and   *)
(* temperature 0 that simulate C; it becomes a system when the four system   *)
(* properties hold at every test, and these properties pass to limits of     *)
(* tests.                                                                    *)
(*                                                                           *)
(*   :beal_wp_frame                the tuple (C,W,v0,lab) of type            *)
(*                                 beal_wp_test_price#                       *)
(*                                 ((K->bool)->real->beal_wp_test_price)#    *)
(*                                 (K->bool)#(beal_sm->bool)                 *)
(*   beal_wp_frame k fr            fr is a frame                             *)
(*   beal_wp_frame_c fr, beal_wp_frame_w fr, beal_wp_frame_v0 fr             *)
(*                                 the prices C and W, the base place        *)
(*   beal_wp_frame_lab fr          the set of the laboratories               *)
(*   BEAL_WP_FRAME_TUPLE           the components of an explicit tuple       *)
(*   BEAL_WP_FRAME_NUMBER_FIELD, _V0, _LAB                                   *)
(*                                 the typing                                *)
(*   BEAL_WP_FRAME_ICE, BEAL_WP_FRAME_WARM                                   *)
(*                                 the two conditions on C and W             *)
(*   BEAL_WP_FRAME_COLD            beal_wp_test_price_at for C at v0 and     *)
(*                                 temperature 0                             *)
(*   beal_wp_frame_ok k fr A t     the four system properties at the test t  *)
(*   BEAL_WP_FRAME_OK_SAME, _OK_HOM, _OK_DOM, _OK_PF                         *)
(*                                 the four properties                       *)
(*   BEAL_WP_FRAME_ASSEMBLE        a frame that is OK at every test is a     *)
(*                                 system                                    *)
(*   BEAL_WP_FRAME_DISCOUNT_ZERO   the discount by 0 of a test               *)
(*   BEAL_WP_FRAME_OK_LIMIT        the properties pass to limits of tests    *)
(* The projections are proved by unfolding.                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A frame is the tuple fr = (C,W,v0,lab). The laboratories are one        *)
(*   component, the set lab: they enter BEAL_WP_FRAME_ICE,                   *)
(*   BEAL_WP_FRAME_OK_SAME and BEAL_WP_FRAME_ASSEMBLE only as a set, and     *)
(*   beal_wp_test_price_transfer is over a set of oracles                    *)
(*   (Beal/beal_window_price_test_price.ml). The laboratories are scaled     *)
(*   models Z:beal_sm over the type variables B, I of the type of the frame, *)
(*   so the predicate of a frame needs no phantom argument;                  *)
(*   BEAL_WP_FRAME_WARM and BEAL_WP_FRAME_COLD speak of                      *)
(*   beal_wp_test_price_at at these types.                                   *)
(* - beal_wp_frame k fr contains number_field k, the typing of v0 and the    *)
(*   typing of lab (every member is a scaled model at v0 and temperature     *)
(*   &0).                                                                    *)
(* - beal_wp_frame_ok k fr A t is the conjunction of the four properties,    *)
(*   with the typing of the bound places and sets of places inside.          *)
(* - BEAL_WP_FRAME_OK_LIMIT: the sequence of tests is t':num->beal_wp_test   *)
(*   with beal_wp_test k E (t' n) for all n; the limits are                  *)
(*   (.. ---> l) sequentially. The hypothesis on beal_wp_test_covered is     *)
(*   asked only for finite sets of finite places.                            *)
(* - BEAL_WP_FRAME_ASSEMBLE names the system: the triple (C,W,v0) of the     *)
(*   frame is a system at the types B, I of the laboratories (so             *)
(*   ?P. beal_wp_system (:B) (:I) k P).                                      *)
(* - BEAL_WP_FRAME_DISCOUNT_ZERO has no hypothesis (it holds for every       *)
(*   multiplicity function).                                                 *)
(* Inputs: Beal/beal_window_price_system.ml (beal_wp_system,                 *)
(* beal_wp_test_price_at, BEAL_SM_TEST_PRICE_AT for the test price of a      *)
(* scaled model).                                                            *)
(* Proof of BEAL_WP_FRAME_OK_LIMIT: the price of t' n tends to the price of  *)
(* t plus ta for every oracle b with beal_wp_test_price_at (the hypothesis   *)
(* on the limits at d = 0, g = 1 with BEAL_WP_FRAME_DISCOUNT_ZERO and        *)
(* BEAL_WP_TEST_SCALE_ONE); then uniqueness of limits (REALLIM_UNIQUE with   *)
(* TRIVIAL_LIMIT_SEQUENTIALLY) for same and hom, REALLIM_LE in the form of   *)
(* the lemma BEAL_WP_FRAME_LIMIT_LE for dom and pf (REALLIM_SUM,             *)
(* REALLIM_LMUL, REALLIM_SUB, REALLIM_ADD); the oracles are                  *)
(* BEAL_SM_TEST_PRICE_AT for the laboratories, BEAL_WP_FRAME_COLD and        *)
(* BEAL_WP_FRAME_WARM.                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_system.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Frames: candidate data for constructing a system.                         *)
(* ------------------------------------------------------------------------- *)

(* The type of a frame: (C, W, v0, lab) with lab the set of the              *)
(* laboratories                                                              *)
new_type_abbrev("beal_wp_frame",
 `:beal_wp_test_price#((K->bool)->real->beal_wp_test_price)#(K->bool)#
   (beal_sm->bool)`);;

let beal_wp_frame_c = new_definition
 `beal_wp_frame_c (fr:beal_wp_frame) = FST fr`;;

let beal_wp_frame_w = new_definition
 `beal_wp_frame_w (fr:beal_wp_frame) = FST(SND fr)`;;

let beal_wp_frame_v0 = new_definition
 `beal_wp_frame_v0 (fr:beal_wp_frame) = FST(SND(SND fr))`;;

(* The set of the laboratories *)
let beal_wp_frame_lab = new_definition
 `beal_wp_frame_lab (fr:beal_wp_frame) = SND(SND(SND fr))`;;

(* fr is a frame. The conjuncts: the typing (k is a number field, v0 a       *)
(* finite place, the members of lab scaled models at v0 and temperature 0),  *)
(* then the conditions BEAL_WP_FRAME_ICE and BEAL_WP_FRAME_WARM.             *)
let beal_wp_frame = new_definition
 `beal_wp_frame (k:K ring) (fr:beal_wp_frame) <=>
    number_field k /\
    beal_wp_frame_v0 fr IN tr_arith_fin_place k /\
    (!Z. Z IN beal_wp_frame_lab fr
         ==> beal_sm_scaled_model k (beal_wp_frame_v0 fr) (&0) Z) /\
    beal_wp_test_price_transfer k (beal_wp_frame_c fr)
      {beal_sm_test_price k (beal_wp_frame_v0 fr) (&0) Z | Z |
       Z IN beal_wp_frame_lab fr} /\
    (!v kappa.
        v IN tr_arith_fin_place k /\ &0 < kappa
        ==> beal_wp_test_price_at (:B) (:I) k (beal_wp_frame_w fr v kappa)
                                  v kappa)`;;

(* The components of an explicit tuple (for the constructions) *)
let BEAL_WP_FRAME_TUPLE = prove
 (`!(C:beal_wp_test_price) W v0 (lab:beal_sm->bool).
        beal_wp_frame_c (C,W,v0,lab) = C /\
        beal_wp_frame_w (C,W,v0,lab) = W /\
        beal_wp_frame_v0 (C,W,v0,lab) = v0 /\
        beal_wp_frame_lab (C,W,v0,lab) = lab`,
  REWRITE_TAC[beal_wp_frame_c; beal_wp_frame_w; beal_wp_frame_v0;
              beal_wp_frame_lab]);;

(* k is a number field *)
let BEAL_WP_FRAME_NUMBER_FIELD = prove
 (`!(k:K ring) (fr:beal_wp_frame). beal_wp_frame k fr ==> number_field k`,
  SIMP_TAC[beal_wp_frame]);;

(* The base place is a finite place *)
let BEAL_WP_FRAME_V0 = prove
 (`!(k:K ring) (fr:beal_wp_frame).
        beal_wp_frame k fr ==> beal_wp_frame_v0 fr IN tr_arith_fin_place k`,
  SIMP_TAC[beal_wp_frame]);;

(* The laboratories are scaled models at the base place and temperature 0 *)
let BEAL_WP_FRAME_LAB = prove
 (`!(k:K ring) (fr:beal_wp_frame) Z.
        beal_wp_frame k fr /\ Z IN beal_wp_frame_lab fr
        ==> beal_sm_scaled_model k (beal_wp_frame_v0 fr) (&0) Z`,
  SIMP_TAC[beal_wp_frame]);;

let BEAL_WP_FRAME_ICE = prove
 (`!(k:K ring) (fr:beal_wp_frame).
        beal_wp_frame k fr
        ==> beal_wp_test_price_transfer k (beal_wp_frame_c fr)
              {beal_sm_test_price k (beal_wp_frame_v0 fr) (&0) Z | Z |
               Z IN beal_wp_frame_lab fr}`,
  SIMP_TAC[beal_wp_frame]);;

let BEAL_WP_FRAME_WARM = prove
 (`!(k:K ring) (fr:beal_wp_frame) v kappa.
        beal_wp_frame k fr /\ v IN tr_arith_fin_place k /\ &0 < kappa
        ==> beal_wp_test_price_at (:B) (:I) k (beal_wp_frame_w fr v kappa)
                                  v kappa`,
  SIMP_TAC[beal_wp_frame]);;

let BEAL_WP_FRAME_COLD = prove
 (`!(k:K ring) (fr:beal_wp_frame).
        beal_wp_frame k fr
        ==> beal_wp_test_price_at (:B) (:I) k (beal_wp_frame_c fr)
                                  (beal_wp_frame_v0 fr) (&0)`,
  ASM_SMT_TAC[beal_wp_test_price_at; BEAL_WP_TEST_PRICE_TRANSFER_MONO;
    BEAL_WP_FRAME_ICE; BEAL_WP_FRAME_LAB]);;

(* ------------------------------------------------------------------------- *)
(* The system properties at a single test.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_wp_frame_ok = new_definition
 `beal_wp_frame_ok (k:K ring) (fr:beal_wp_frame) (A:beal_env)
                   (t:beal_wp_test) <=>
    (!Z. Z IN beal_wp_frame_lab fr /\ beal_wp_test_taps t
         ==> beal_sm_test_price k (beal_wp_frame_v0 fr) (&0) Z A t =
             beal_wp_frame_c fr A t) /\
    (!g. &0 < g
         ==> beal_wp_frame_c fr A (beal_wp_test_scale g t) =
             g * beal_wp_frame_c fr A t) /\
    (!v kappa.
        v IN tr_arith_fin_place k /\ &0 < kappa /\ beal_wp_test_pure k t
        ==> beal_wp_frame_w fr v kappa A t <= beal_wp_frame_c fr A t) /\
    (!kappa s.
        &0 < kappa /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        beal_wp_test_covered k s t
        ==> sum s (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_frame_c fr A t -
                        beal_wp_frame_w fr v kappa A t)) <=
            beal_wp_frame_c fr A (beal_wp_test_discount kappa t) -
            beal_wp_frame_c fr A t + kappa * beal_wp_test_fee k A t)`;;

let BEAL_WP_FRAME_OK_SAME = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t Z.
        beal_wp_frame_ok k fr A t /\
        Z IN beal_wp_frame_lab fr /\ beal_wp_test_taps t
        ==> beal_sm_test_price k (beal_wp_frame_v0 fr) (&0) Z A t =
            beal_wp_frame_c fr A t`,
  SIMP_TAC[beal_wp_frame_ok]);;

let BEAL_WP_FRAME_OK_HOM = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t g.
        beal_wp_frame_ok k fr A t /\ &0 < g
        ==> beal_wp_frame_c fr A (beal_wp_test_scale g t) =
            g * beal_wp_frame_c fr A t`,
  SIMP_TAC[beal_wp_frame_ok]);;

let BEAL_WP_FRAME_OK_DOM = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t v kappa.
        beal_wp_frame_ok k fr A t /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\ beal_wp_test_pure k t
        ==> beal_wp_frame_w fr v kappa A t <= beal_wp_frame_c fr A t`,
  SIMP_TAC[beal_wp_frame_ok]);;

let BEAL_WP_FRAME_OK_PF = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t kappa s.
        beal_wp_frame_ok k fr A t /\
        &0 < kappa /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        beal_wp_test_covered k s t
        ==> sum s (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_frame_c fr A t -
                        beal_wp_frame_w fr v kappa A t)) <=
            beal_wp_frame_c fr A (beal_wp_test_discount kappa t) -
            beal_wp_frame_c fr A t + kappa * beal_wp_test_fee k A t`,
  SIMP_TAC[beal_wp_frame_ok]);;

(* ------------------------------------------------------------------------- *)
(* From frames to systems; limits of tests.                                  *)
(* ------------------------------------------------------------------------- *)

(* A frame that is OK at every test is a system (the system is named) *)
let BEAL_WP_FRAME_ASSEMBLE = prove
 (`!(k:K ring) (fr:beal_wp_frame).
        beal_wp_frame k fr /\
        (!A t. FINITE (beal_cone_env_carrier A) /\
               ~(beal_cone_env_carrier A = {}) /\
               beal_wp_test k A t
               ==> beal_wp_frame_ok k fr A t)
        ==> beal_wp_system (:B) (:I) k
              (beal_wp_frame_c fr,beal_wp_frame_w fr,beal_wp_frame_v0 fr)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_system; BEAL_WP_SYSTEM_TUPLE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_FRAME_NUMBER_FIELD];
    ASM_MESON_TAC[BEAL_WP_FRAME_V0];
    TRANS_TAC BEAL_WP_TEST_PRICE_TRANSFER_MONO `{beal_sm_test_price (k:K ring)
      (beal_wp_frame_v0 fr) (&0) Z | Z | Z IN beal_wp_frame_lab
      (fr:beal_wp_frame)}` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[BEAL_WP_FRAME_ICE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; beal_wp_test_price_same_taps] THEN
    ASM_SMT_TAC[BEAL_WP_FRAME_LAB; BEAL_WP_FRAME_OK_SAME];
    ASM_SMT_TAC[BEAL_WP_FRAME_WARM];
    ASM_SMT_TAC[BEAL_WP_FRAME_OK_HOM];
    ASM_SMT_TAC[BEAL_WP_FRAME_OK_DOM];
    ASM_SMT_TAC[BEAL_WP_FRAME_OK_PF]]);;

(* The discount by 0 (it holds for every multiplicity function) *)
let BEAL_WP_FRAME_DISCOUNT_ZERO = prove
 (`!t:beal_wp_test. beal_wp_test_discount (&0) t = t`,
  ASM_SIMP_TAC[beal_wp_test_discount; REAL_MUL_LZERO; REAL_SUB_RZERO;
    BEAL_WP_MULTISET_MAP_ID]);;

(* The limits of two sequences of reals are ordered as the sequences are (up *)
(* to a constant c)                                                          *)
let BEAL_WP_FRAME_LIMIT_LE = prove
 (`!f g a b. (f ---> a) sequentially /\ (g ---> b) sequentially
             ==> !c. (!n:num. f n <= g n + c) ==> a <= b + c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC [`f:num->real`; `\n:num. (g:num->real) n + c`] THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; ALWAYS_EVENTUALLY; REALLIM_ADD;
               REALLIM_CONST]);;

let BEAL_WP_FRAME_OK_LIMIT = prove
 (`!(k:K ring) (fr:beal_wp_frame) A E t (t':num->beal_wp_test) ta.
        beal_wp_frame k fr /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_wp_test k A t /\
        (!n:num. beal_wp_test k E (t' n)) /\
        (!n:num. beal_wp_frame_ok k fr E (t' n)) /\
        (!n:num. beal_wp_test_taps t ==> beal_wp_test_taps (t' n)) /\
        (!n:num. beal_wp_test_pure k t ==> beal_wp_test_pure k (t' n)) /\
        (!(n:num) s.
            FINITE s /\ s SUBSET tr_arith_fin_place k /\
            beal_wp_test_covered k s t
            ==> beal_wp_test_covered k s (t' n)) /\
        (!n:num. beal_wp_test_fee k E (t' n) = beal_wp_test_fee k A t) /\
        (!b v kappa d g.
            beal_wp_test_price_at (:B) (:I) k b v kappa /\ &0 < g
            ==> ((\n:num. b E (beal_wp_test_scale g
                                 (beal_wp_test_discount d (t' n)))) --->
                 b A (beal_wp_test_scale g (beal_wp_test_discount d t)) +
                 g * ta) sequentially)
        ==> beal_wp_frame_ok k fr A t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "lim" o check (fun th ->
    is_forall(concl th) && free_in `ta:real` (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_FRAME_COLD) THEN
  (* The prices of t' n tend to the price of t plus ta *)
  SUBGOAL_THEN
   `!b v kappa.
        beal_wp_test_price_at (:B) (:I) (k:K ring) b v kappa
        ==> ((\n:num. b (E:beal_env) ((t':num->beal_wp_test) n)) --->
             b (A:beal_env) (t:beal_wp_test) + ta) sequentially`
   (LABEL_TAC "price") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "lim" (MP_TAC o SPECL
     [`b:beal_wp_test_price`; `v:K->bool`; `kappa:real`; `&0`; `&1`]) THEN
    ASM_REWRITE_TAC[REAL_LT_01; BEAL_WP_FRAME_DISCOUNT_ZERO;
                    BEAL_WP_TEST_SCALE_ONE; REAL_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "price" (fun th -> FIRST_ASSUM(LABEL_TAC "cold" o MATCH_MP th)) THEN
  REWRITE_TAC[beal_wp_frame_ok] THEN REPEAT CONJ_TAC THENL
   [(* same *)
    X_GEN_TAC `Z:beal_sm` THEN STRIP_TAC THEN
    USE_THEN "price" (MP_TAC o SPECL
     [`beal_sm_test_price (k:K ring) (beal_wp_frame_v0 (fr:beal_wp_frame))
                          (&0) (Z:beal_sm)`;
      `beal_wp_frame_v0 (fr:beal_wp_frame)`; `&0`]) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[BEAL_SM_TEST_PRICE_AT; BEAL_WP_FRAME_LAB]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_WP_FRAME_OK_SAME] THEN
    ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY];
    (* hom *)
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN
    USE_THEN "lim" (MP_TAC o SPECL
     [`beal_wp_frame_c (fr:beal_wp_frame)`;
      `beal_wp_frame_v0 (fr:beal_wp_frame)`; `&0`; `&0`; `g:real`]) THEN
    REWRITE_TAC[BEAL_WP_FRAME_DISCOUNT_ZERO] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISPEC `k:K ring` BEAL_WP_FRAME_OK_HOM] THEN
    USE_THEN "cold" (fun th -> DISCH_THEN(fun th' -> MP_TAC(MATCH_MP
      (ISPEC `sequentially` REALLIM_UNIQUE)
      (CONJ TRIVIAL_LIMIT_SEQUENTIALLY (CONJ th'
         (REWRITE_RULE[] (SPEC `g:real` (MATCH_MP REALLIM_LMUL th)))))))) THEN
    REAL_ARITH_TAC;
    (* dom *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "price" (MP_TAC o SPECL
     [`beal_wp_frame_w (fr:beal_wp_frame) v kappa`; `v:K->bool`;
      `kappa:real`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[BEAL_WP_FRAME_WARM]; ALL_TAC] THEN
    USE_THEN "cold" (fun th -> DISCH_THEN(fun th' -> MP_TAC(SPEC `&0`
      (MATCH_MP BEAL_WP_FRAME_LIMIT_LE (CONJ th' th))))) THEN
    REWRITE_TAC[REAL_ADD_RID] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[BEAL_WP_FRAME_OK_DOM]; REAL_ARITH_TAC];
    (* pf *)
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `((\n:num. sum s (\v:K->bool.
          tr_arith_place_weight (k:K ring) (INR v) *
          (beal_wp_frame_c (fr:beal_wp_frame) (E:beal_env)
             ((t':num->beal_wp_test) n) -
           beal_wp_frame_w fr v kappa E (t' n)))) --->
       sum s (\v. tr_arith_place_weight k (INR v) *
                  ((beal_wp_frame_c fr (A:beal_env) (t:beal_wp_test) + ta) -
                   (beal_wp_frame_w fr v kappa A t + ta)))) sequentially`
    MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_SUB THEN
      CONJ_TAC THENL [USE_THEN "cold" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "price" (MP_TAC o SPECL
       [`beal_wp_frame_w (fr:beal_wp_frame) v kappa`; `v:K->bool`;
        `kappa:real`]) THEN
      ASM_SMT_TAC[BEAL_WP_FRAME_WARM];
      ALL_TAC] THEN
    USE_THEN "lim" (MP_TAC o SPECL
     [`beal_wp_frame_c (fr:beal_wp_frame)`;
      `beal_wp_frame_v0 (fr:beal_wp_frame)`; `&0`; `kappa:real`; `&1`]) THEN
    REWRITE_TAC[BEAL_WP_TEST_SCALE_ONE; REAL_MUL_LID; REAL_LT_01] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cold" (fun th -> DISCH_THEN(fun th' -> DISCH_THEN(fun fth ->
      MP_TAC(SPEC `kappa * beal_wp_test_fee (k:K ring) A t`
       (MATCH_MP BEAL_WP_FRAME_LIMIT_LE (CONJ fth
         (REWRITE_RULE[] (MATCH_MP REALLIM_SUB (CONJ th' th))))))))) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `fr:beal_wp_frame`; `E:beal_env`;
        `(t':num->beal_wp_test) n`; `kappa:real`; `s:(K->bool)->bool`]
       BEAL_WP_FRAME_OK_PF) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_ARITH `(a + c) - (b + c):real = a - b`]]]);;

type_invention_error := false;;
