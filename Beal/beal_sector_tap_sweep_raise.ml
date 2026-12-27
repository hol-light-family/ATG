(* ========================================================================= *)
(* The sweep cost bound for literal taps on sign-symmetric input. If the     *)
(* input vector y has, for every row index a, a symmetry of its environment  *)
(* that changes the sign of the coordinate a alone, the mean square of a     *)
(* residual value is at most the square of the residual length               *)
(* (BEAL_STAP_RESIDUAL_MOMENT), and the taps of the rows of B y at the       *)
(* depths h cost, given the tap of y at depth t, the sum of (h a - t) times  *)
(* the residual lengths plus a constant per embedding                        *)
(* (BEAL_STAP_RESIDUAL_LITERAL_BOUND).                                       *)
(*                                                                           *)
(*   BEAL_STAP_RESIDUAL_FLIP_PAIR       the mean square of g + f, for f kept *)
(*                                      and g negated by a symmetry          *)
(*   BEAL_STAP_RESIDUAL_FLIP_SUM        the mean square of a sum over s      *)
(*                                      whose terms have sign symmetries     *)
(*   BEAL_STAP_RESIDUAL_MOMENT          the mean square of a residual value  *)
(*   BEAL_STAP_RESIDUAL_LITERAL_BOUND   the literal bound                    *)
(* Lemmas: BEAL_STAP_SWEEP_RAISE_VALUE_RESTRICTION (the residual value and   *)
(* the residual code depend on y on A only), BEAL_STAP_SWEEP_RAISE_ONE (the  *)
(* bound for one index a and one embedding).                                 *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_sweep_definitions.ml and                   *)
(* Beal/beal_sector_tap_sweep_recover.ml have the details of                 *)
(* beal_stap_residual, beal_stap_residual_value and                          *)
(* beal_stap_residual_code).                                                 *)
(* - The finite set X is X:C->bool (BEAL_STAP_RESIDUAL_FLIP_PAIR,            *)
(*   _FLIP_SUM, _MOMENT: any type C; BEAL_STAP_RESIDUAL_LITERAL_BOUND: the   *)
(*   carrier of the environment E:beal_env). The mean over X is the sum over *)
(*   X divided by &(CARD X) (as in Beal/beal_sector_tap_sweep_price.ml; it   *)
(*   is 0 for X = {}). A symmetry of X is e with BIJ e X X.                  *)
(* - Complex numbers: the sum over a finite set is vsum, the norm is norm,   *)
(*   -z is --z. The index set is a finite set A:M->bool, the set s of        *)
(*   BEAL_STAP_RESIDUAL_FLIP_SUM a finite set s:M->bool.                     *)
(* - The input is y:C->M->K (BEAL_STAP_RESIDUAL_LITERAL_BOUND: y:idx->M->K)  *)
(*   with y x b an integer of k for x IN X, b IN A; the negative of y x a is *)
(*   ring_neg k (y x a).                                                     *)
(* - The embedding sg ranges over complex_embeddings k in the hypothesis for *)
(*   all sg and in the sum over sg; the sg of the conclusion of              *)
(*   BEAL_STAP_RESIDUAL_MOMENT is an element of complex_embeddings k (the    *)
(*   conditions of beal_stap_residual are stated for these).                 *)
(* - BEAL_STAP_RESIDUAL_LITERAL_BOUND: E:beal_env is one environment with    *)
(*   finite nonempty carrier, the readings are on \i. E; the sector is sj;   *)
(*   the tapped value y is a function-valued map: its tap and its typing are *)
(*   those of the normalized map \x. RESTRICTION A (y x) (two functions that *)
(*   agree on A give the same map; the convention of                         *)
(*   Beal/beal_sector_tap_casting.ml and of the laws BEAL_PC_WORLD_TYPED_PI, *)
(*   BEAL_PC_WORLD_AT_PI); the row a of B applied to y x is                  *)
(*   ring_sum k A (\c. ring_mul k (B a c) (y x c)); the degree of k is       *)
(*   extension_degree (subfield_generated k {},k) I (the number of the       *)
(*   elements of complex_embeddings k: COMPLEX_EMBEDDINGS_HAS_SIZE); a bound *)
(*   by a constant e is beal_pc_read_bound .. (\i. e).                       *)
(* - The reals t, q (the slack of this file) are typed :real explicitly.     *)
(* - BEAL_STAP_RESIDUAL_FLIP_SUM: the hypothesis is asked for a IN s and     *)
(*   b IN s only.                                                            *)
(* - The typing hypotheses are written out; the symmetries are bijections of *)
(*   the carrier, and their equations are asked on the carrier and for       *)
(*   indices in A.                                                           *)
(* Inputs: Beal/beal_sector_tap_sweep_definitions.ml (beal_stap_residual,    *)
(* BEAL_STAP_RESIDUAL_NONNEG, _NORM_SQ),                                     *)
(* Beal/beal_sector_tap_sweep_recover.ml (beal_stap_residual_value,          *)
(* beal_stap_residual_code, BEAL_STAP_RESIDUAL_VALUE_EQ_SUM,                 *)
(* BEAL_STAP_RESIDUAL_RECOVER), Beal/beal_sector_tap_sweep_price.ml          *)
(* (BEAL_STAP_TAP_FLOOR_BOUND).                                              *)
(* Proofs. BEAL_STAP_RESIDUAL_FLIP_PAIR: the parallelogram law and the       *)
(* reindexing by the symmetry; BEAL_STAP_RESIDUAL_FLIP_SUM: induction on s   *)
(* from BEAL_STAP_RESIDUAL_FLIP_PAIR; BEAL_STAP_RESIDUAL_MOMENT:             *)
(* BEAL_STAP_RESIDUAL_VALUE_EQ_SUM, BEAL_STAP_RESIDUAL_FLIP_SUM,             *)
(* BEAL_STAP_RESIDUAL_NORM_SQ; BEAL_STAP_RESIDUAL_LITERAL_BOUND:             *)
(* BEAL_PC_READ_BOUND_FINSET_SUP over A and over complex_embeddings k,       *)
(* BEAL_STAP_SWEEP_RAISE_ONE (from BEAL_STAP_TAP_FLOOR_BOUND and             *)
(* BEAL_STAP_RESIDUAL_MOMENT), BEAL_STAP_RESIDUAL_RECOVER,                   *)
(* BEAL_PC_READ_BOUND_MONO.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_sweep_definitions.ml";;
needs "Beal/beal_sector_tap_sweep_recover.ml";;
needs "Beal/beal_sector_tap_sweep_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Second moments under sign symmetries.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_RESIDUAL_FLIP_PAIR = prove
 (`!(X:C->bool) (f:C->complex) g e.
        FINITE X /\ BIJ e X X /\
        (!x. x IN X ==> f (e x) = f x) /\
        (!x. x IN X ==> g (e x) = --(g x))
        ==> sum X (\x. norm(g x + f x) pow 2) / &(CARD X) =
            sum X (\x. norm(g x) pow 2) / &(CARD X) +
            sum X (\x. norm(f x) pow 2) / &(CARD X)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[real_div; GSYM REAL_ADD_RDISTRIB] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `sum X (\x:C. norm((g:C->complex) x + f x) pow 2) =
    sum X (\x. norm(f x - g x) pow 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`e:C->C`; `\x:C. norm((g:C->complex) x + f x) pow 2`; `X:C->bool`]
     SUM_IMAGE) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (e:C->C) X = X` SUBST1_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `s + s = &2 * (a + b) ==> s = a + b`) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  REWRITE_TAC[NORM_POW_2] THEN VECTOR_ARITH_TAC);;

(* s is a finite set of indices *)
let BEAL_STAP_RESIDUAL_FLIP_SUM = prove
 (`!(X:C->bool) (f:C->M->complex) (s:M->bool).
        FINITE X /\ FINITE s /\
        (!a. a IN s
             ==> ?e. BIJ e X X /\
                     (!x. x IN X ==> f (e x) a = --(f x a)) /\
                     (!x b. x IN X /\ b IN s /\ ~(b = a)
                            ==> f (e x) b = f x b))
        ==> sum X (\x. norm(vsum s (\a. f x a)) pow 2) / &(CARD X) =
            sum s (\a. sum X (\x. norm(f x a) pow 2) / &(CARD X))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `FINITE (X:C->bool)` THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:M->bool`,`s:M->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NORM_0; REAL_POW_ZERO; ARITH_EQ;
                SUM_0; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:M`; `s:M->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:M`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->C` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_STAP_RESIDUAL_FLIP_PAIR THEN
  ASM_SMT_TAC[VSUM_EQ]);;

let BEAL_STAP_RESIDUAL_MOMENT = prove
 (`!(k:K ring) (A:M->bool) B h w len r (X:C->bool) (y:C->M->K) (q:real)
    a sg.
        number_field k /\ FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        FINITE X /\ ~(X = {}) /\
        (!x b. x IN X /\ b IN A
               ==> y x b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A
             ==> ?e. BIJ e X X /\
                     (!x. x IN X ==> y (e x) b = ring_neg k (y x b)) /\
                     (!x c. x IN X /\ c IN A /\ ~(c = b)
                            ==> y (e x) c = y x c)) /\
        (!x sg' b. x IN X /\ sg' IN complex_embeddings k /\ b IN A
                   ==> norm(sg' (y x b)) <= exp(w b + q)) /\
        a IN A /\ sg IN complex_embeddings k
        ==> sum X (\x. norm(beal_stap_residual_value k A B r a sg (y x))
                       pow 2) / &(CARD X) <=
            exp(len sg a + q) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,complex_ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:K ring` RING_OF_INTEGERS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  ABBREV_TAC
   `T' = \b:M. vsum A (\c:M. beal_stap_residual_lo r sg a c *
                            (sg:K->complex) ((B:M->M->K) c b))` THEN
  SUBGOAL_THEN
   `sum X (\x:C. norm(beal_stap_residual_value (k:K ring) A B r a sg
                        ((y:C->M->K) x)) pow 2) =
    sum X (\x. norm(vsum A (\b. (T':M->complex) b * sg (y x b))) pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `A:M->bool`; `B:M->M->K`;
      `r:(M->num)#((K->complex)->M->M->complex)`; `a:M`; `sg:K->complex`;
      `(y:C->M->K) x`] BEAL_STAP_RESIDUAL_VALUE_EQ_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "T'" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`X:C->bool`;
    `\(x:C) (b:M). (T':M->complex) b * (sg:K->complex) ((y:C->M->K) x b)`;
    `A:M->bool`] BEAL_STAP_RESIDUAL_FLIP_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; COMPLEX_RING_CLAUSES;
     COMPLEX_MUL_RNEG];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum A (\b:M. (norm((T':M->complex) b) pow 2 * exp(&2 * w b)) *
                 exp(&2 * q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:M` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum X (\x:C. (norm((T':M->complex) b) pow 2 * exp(&2 * w b)) *
                   exp(&2 * q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_MUL_ASSOC;
       REAL_LE_LMUL; REAL_EXP_ADD; REAL_EXP_N;
       REAL_POW_LE2; NORM_POS_LE];
      ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC];
    REWRITE_TAC[SUM_RMUL; GSYM REAL_EXP_N; REAL_ADD_LDISTRIB; REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC_ALL BEAL_STAP_RESIDUAL_NORM_SQ) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "T'" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The literal bound.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The residual value and the residual code depend on y on A only            *)
let BEAL_STAP_SWEEP_RAISE_VALUE_RESTRICTION = prove
 (`(!(k:K ring) (A:M->bool) B r a sg u.
        beal_stap_residual_value k A B r a sg (RESTRICTION A u) =
        beal_stap_residual_value k A B r a sg u) /\
   (!(k:K ring) (A:M->bool) B r a sg u.
        beal_stap_residual_code k A B r a sg (RESTRICTION A u) =
        beal_stap_residual_code k A B r a sg u)`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[beal_stap_residual_value] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION];
    SIMP_TAC[beal_stap_residual_code]]);;

(* The bound for one index a and one embedding (BEAL_STAP_TAP_FLOOR_BOUND    *)
(* with BEAL_CONE_ENV_TYPED_POST and BEAL_STAP_RESIDUAL_MOMENT)              *)
let BEAL_STAP_SWEEP_RAISE_ONE = prove
 (`!(L:beal_series) (k:K ring) (A:M->bool) B h w len r E sj
    (t:real) (q:real) (y:idx->M->K) a sg.
        beal_pc_series L /\ number_field k /\ FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        (!x b. x IN beal_cone_env_carrier E /\ b IN A
               ==> y x b IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> t <= h a) /\ &0 <= q /\
        beal_cone_env_typed E sj (\x. RESTRICTION A (y x)) /\
        (!a. a IN A
             ==> ?e. BIJ e (beal_cone_env_carrier E)
                           (beal_cone_env_carrier E) /\
                     (!x. x IN beal_cone_env_carrier E
                          ==> y (e x) a = ring_neg k (y x a)) /\
                     (!x b. x IN beal_cone_env_carrier E /\ b IN A /\
                            ~(b = a)
                            ==> y (e x) b = y x b)) /\
        (!x sg a. x IN beal_cone_env_carrier E /\
                  sg IN complex_embeddings k /\ a IN A
                  ==> norm(sg (y x a)) <= exp(w a + q)) /\
        a IN A /\ sg IN complex_embeddings k
        ==> beal_pc_read_bound L (\i. E)
              (beal_pc_read_tap L (\i. E) (beal_cone_up (h a))
                 (\i x. beal_stap_residual_code k A B r a sg (y x)))
              (beal_pc_read_tap L (\i. E) (beal_cone_up t)
                 (\i x. beal_stap_residual_code k A B r a sg (y x)))
              (\i. beal_cone_sector_mass sj * (h a - t) *
                   ((len sg a + q) + &7))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_residual_code] THEN
  MATCH_MP_TAC BEAL_STAP_TAP_FLOOR_BOUND THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_RESIDUAL_NONNEG];
    FIRST_ASSUM(MP_TAC o ISPECL [`\u:M->K. beal_stap_residual_value (k:K ring) A B r a sg
      u`] o MATCH_MP BEAL_CONE_ENV_TYPED_POST) THEN
    ASM_REWRITE_TAC[BEAL_STAP_SWEEP_RAISE_VALUE_RESTRICTION];
    MATCH_MP_TAC BEAL_STAP_RESIDUAL_MOMENT THEN
    MAP_EVERY EXISTS_TAC [`h:M->real`; `w:M->real`] THEN
    ASM_REWRITE_TAC[]]);;

(* The sweep cost bound for literal taps on sign-symmetric input *)
let BEAL_STAP_RESIDUAL_LITERAL_BOUND = prove
 (`!(L:beal_series) (k:K ring) (A:M->bool) B h w len r E sj
    (t:real) (q:real) (y:idx->M->K).
        beal_pc_series L /\ number_field k /\ FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        (!x b. x IN beal_cone_env_carrier E /\ b IN A
               ==> y x b IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> t <= h a) /\ &0 <= q /\
        beal_cone_env_typed E sj (\x. RESTRICTION A (y x)) /\
        (!a. a IN A
             ==> ?e. BIJ e (beal_cone_env_carrier E)
                           (beal_cone_env_carrier E) /\
                     (!x. x IN beal_cone_env_carrier E
                          ==> y (e x) a = ring_neg k (y x a)) /\
                     (!x b. x IN beal_cone_env_carrier E /\ b IN A /\
                            ~(b = a)
                            ==> y (e x) b = y x b)) /\
        (!x sg a. x IN beal_cone_env_carrier E /\
                  sg IN complex_embeddings k /\ a IN A
                  ==> norm(sg (y x a)) <= exp(w a + q))
        ==> beal_pc_read_bound L (\i. E)
              (beal_pc_read_fsup L (\i. E) A
                 (\a. beal_pc_read_tap L (\i. E) (beal_cone_up (h a))
                        (\i x. ring_sum k A
                                 (\c. ring_mul k (B a c) (y x c)))))
              (beal_pc_read_tap L (\i. E) (beal_cone_up t)
                 (\i x. RESTRICTION A (y x)))
              (\i. beal_cone_sector_mass sj *
                   sum A (\a. (h a - t) *
                              (sum (complex_embeddings k) (\sg. len sg a) +
                               &(extension_degree
                                   (subfield_generated k {},k) I) *
                               (q + &7))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. (E:beal_env))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  ABBREV_TAC
   `RR = \(d:real) (a:M) (sg:K->complex).
           beal_pc_read_tap (L:beal_series) (\i. E) (beal_cone_up d)
             (\(i:I) (x:idx).
                 beal_stap_residual_code (k:K ring) A B r a sg
                   ((y:idx->M->K) x))` THEN
  SUBGOAL_THEN
   `!d a sg. beal_pc_read (L:beal_series) (\i. E)
               ((RR:real->M->(K->complex)->beal_probe) d a sg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a sg. a IN A /\ sg IN complex_embeddings (k:K ring)
           ==> beal_pc_read_bound (L:beal_series) (\i. E)
                 ((RR:real->M->(K->complex)->beal_probe) (h a) a sg)
                 (RR t a sg)
                 (\i. beal_cone_sector_mass sj * (h a - t) *
                      ((len sg a + q) + &7))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "RR" THEN
    MATCH_MP_TAC BEAL_STAP_SWEEP_RAISE_ONE THEN
    EXISTS_TAC `w:M->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (A:M->bool)
      (\a. sum (complex_embeddings (k:K ring))
             (\sg. beal_cone_sector_mass sj * (h a - t) *
                   ((len sg a + q) + &7))) =
    beal_cone_sector_mass sj *
    sum A (\a. (h a - t) *
               (sum (complex_embeddings k) (\sg. len sg a) +
                &(extension_degree (subfield_generated k {},k) I) *
                (q + &7)))`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:M` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_LMUL; GSYM REAL_ADD_ASSOC; SUM_ADD; SUM_CONST] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_fsup (L:beal_series) (\i. E) (A:M->bool)
       (\a. beal_pc_read_fsup L (\i. E) (complex_embeddings (k:K ring))
              ((RR:real->M->(K->complex)->beal_probe) (h a) a))`;
    `beal_pc_read_fsup (L:beal_series) (\i. E) (A:M->bool)
       (\a. beal_pc_read_fsup L (\i. E) (complex_embeddings (k:K ring))
              ((RR:real->M->(K->complex)->beal_probe) t a))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP; BEAL_PC_READ_TAP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_BOUND_FINSET_SUP; BEAL_PC_READ_FSUP];
    REWRITE_TAC[beal_pc_read_le; beal_pc_read_fsup; beal_pc_read_bot] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `\i:I. (E:beal_env)`;
      `beal_cone_up (h (a:M))`;
      `\(i:I) (x:idx). ring_sum (k:K ring) A
          (\c. ring_mul k (B (a:M) c) ((y:idx->M->K) x c))`;
      `x:beal_val`] BEAL_PC_WORLD_SEES_TAP) THEN
    ASM_REWRITE_TAC[beal_pc_world_sees] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `A:M->bool`; `B:M->M->K`; `h:M->real`;
      `w:M->real`; `len:(K->complex)->M->real`;
      `r:(M->num)#((K->complex)->M->M->complex)`; `W:beal_pc_world`;
      `\(i:I) (v:beal_pc_samples). (y:idx->M->K) ((x:beal_val) i v)`;
      `a:M`] BEAL_STAP_RESIDUAL_RECOVER) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[beal_pc_val;
      BEAL_PC_WORLD_SEES_TAP; beal_pc_world_sees];
    REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "s") THEN
    BEAL_PC_NORMAL_TAC[] THEN
    REMOVE_THEN "s" MP_TAC THEN EXPAND_TAC "RR" THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PC_WORLD_SEES_TAP] THEN
    DISCH_TAC THEN X_GEN_TAC `a:M` THEN DISCH_TAC THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `beal_cone_up t`;
      `\(i:I) (v:beal_pc_samples).
          RESTRICTION (A:M->bool) ((y:idx->M->K) ((x:beal_val) i v))`;
      `\(i:I) (u:M->K). beal_stap_residual_code (k:K ring) A B r a sg u`]
     BEAL_PC_WORLD_AT_MAP) THEN
    ASM_REWRITE_TAC[BEAL_STAP_SWEEP_RAISE_VALUE_RESTRICTION]]);;

type_invention_error := false;;
