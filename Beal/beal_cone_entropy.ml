(* ========================================================================= *)
(* The cone price of copying taps. With backs, a typed tap at the rear sites *)
(* is free, so adding copies of a held tap at further sites costs at most    *)
(* the increase of the width against the rear sites times the log of the     *)
(* number of values on the projection; in the limit: copies that do not      *)
(* raise the top temperature in the sector are free                          *)
(* (BEAL_CONE_PROOF_COST_TAPS_EQ); on the concentrated batches of a power    *)
(* the number of words of values is bounded by a Kraft sum, which gives the  *)
(* cross entropy bound (BEAL_CONE_PROOF_COST_TAPS_LE); below a separating    *)
(* view sufficiently cold taps are free (BEAL_CONE_PROOF_FREE_LOW).          *)
(*                                                                           *)
(*   beal_cone_proof_diff si S tt r    the width increment against the rear  *)
(*                                     sites                                 *)
(*                                                                           *)
(* BEAL_CONE_PROOF_COST_TAPS_EQ, _COST_TAPS_LE and _FREE_LOW are the proofs  *)
(* of three laws of the costs. Each is stated in exactly the form of the law *)
(* BEAL_CONE_COSTS_COST_TAPS_EQ, _COST_TAPS_LE, _FREE_LOW of                 *)
(* Beal/beal_cone.ml (same variables, same hypotheses in the same order,     *)
(* same conclusion; see the header of that file for the choices made there), *)
(* and the law is proved there by MATCH_ACCEPT_TAC. This file does not need  *)
(* Beal/beal_cone.ml and uses no law: its proofs use the theorems            *)
(* BEAL_CONE_PROOF_... (BEAL_CONE_PROOF_COST_MONO of                         *)
(* Beal/beal_cone_limit.ml, BEAL_CONE_PROOF_CONCENTRATION,                   *)
(* BEAL_CONE_PROOF_ORD_BATCH_LE and those of this file).                     *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone.ml and Beal/beal_cone_projection.ml).    *)
(* - The tapped function is f:idx->B for any type B (in                      *)
(*   BEAL_CONE_PROOF_FREE_LOW f:idx->idx with values in X); the finite sets  *)
(*   of sites are S, tt with FINITE; the sector is si; rows R of X are given *)
(*   by beal_cone_rows R /\ beal_cone_rows_carrier R = X, and their          *)
(*   environment is beal_cone_rows_env R; an environment A of X is given by  *)
(*   beal_cone_env_carrier A = X.                                            *)
(* - That b holds c is beal_cone_proof_holds L X b c; in                     *)
(*   BEAL_CONE_PROOF_COST_TAPS_EQ and _COST_TAPS_LE the hypothesis is        *)
(*   written out, beal_cone_body_add L X b (beal_cone_body_taps L X S f)     *)
(*   SUBSET b, as in Beal/beal_cone.ml.                                      *)
(* - A limit for r to infinity is (g ---> l) at_posinfinity; the logarithm   *)
(*   is lib_rlog; the width is tr_tensor_flat_width; the rear sites are      *)
(*   beal_cone_proof_tail si r; the sectorial width of a set of sites is     *)
(*   beal_cone_sector_w si; s in the sector is                               *)
(*   s IN beal_cone_sector_set si; the top temperature is                    *)
(*   beal_cone_top_temp.                                                     *)
(* - BEAL_CONE_PROOF_ORD_DIFF: the injective map e from Z to X is            *)
(*   e:idx->idx with values in X on Z, injective on Z; the number of values  *)
(*   on the projection is CARD (IMAGE (\z. f (e z)) Z).                      *)
(* - BEAL_CONE_PROOF_BATCH_DIFF: the number of words of values on the batch  *)
(*   is CARD (IMAGE (beal_cone_proof_word f n) s).                           *)
(* - BEAL_CONE_PROOF_COST_ENTROPY: the values lie in a finite set Y of type  *)
(*   B containing the values f x, x in X, and the Kraft sum is over Y        *)
(*   (BEAL_CONE_PROOF_COST_TAPS_LE is the case Y = IMAGE f X).               *)
(* The proofs: BEAL_CONE_PROOF_DIFF_LIMIT is BEAL_CONE_PROOF_WIDTH_TAIL_SUB; *)
(* BEAL_CONE_PROOF_ORD_DIFF is BEAL_CONE_PROOF_FREE_REAR,                    *)
(* BEAL_CONE_PROOF_ORD_TAPS_IMAGE and BEAL_CONE_PROOF_ORD_MONO;              *)
(* BEAL_CONE_PROOF_COST_TAPS_EQ compares the limit of                        *)
(* BEAL_CONE_PROOF_TENDSTO_DELTA with the limit 0 of beal_cone_proof_diff    *)
(* times a constant (REALLIM_LE at_posinfinity; BEAL_CONE_SECTOR_WIDTH_CONGR *)
(* with BEAL_CONE_TOP_TEMP_LE, _MONO for the equality of the widths;         *)
(* BEAL_CONE_PROOF_COST_MONO for the other inequality;                       *)
(* BEAL_CONE_ENV_ROWS_EXISTS for a presentation);                            *)
(* BEAL_CONE_PROOF_BATCH_DIFF is BEAL_CONE_PROOF_ORD_DIFF on the words       *)
(* presentation (BEAL_CONE_PROOF_WORDS_TYPED, _HOLDS_POWER, _POWER_TAPS,     *)
(* _POWER_ADD, _POWER_BACKED, _BATCH_POWER); BEAL_CONE_PROOF_COST_ENTROPY    *)
(* takes eps -> 0 from the right (by BEAL_CONE_PROOF_LE_OF_FORALL_EPS: a     *)
(* real bounded by a * ((1 + e) * c) + e for every e > 0 is bounded by       *)
(* a * c) of a limit r -> infinity, at each r using                          *)
(* BEAL_CONE_PROOF_CONCENTRATION, BEAL_CONE_PROOF_KRAFT with d = 0 for the   *)
(* set of words of values on the batch, BEAL_CONE_PROOF_BATCH_DIFF,          *)
(* BEAL_CONE_PROOF_ORD_BATCH_LE and BEAL_CONE_PROOF_DIFF_NONNEG.             *)
(* In BEAL_CONE_PROOF_FREE_LOW the coordinate of an assignment x at a site p *)
(* of the separating view V is its class {z | rh_view_rel V p x z} (a set of *)
(* idx; a tapped function may have values of any type), so that two          *)
(* assignments have the same coordinate at p iff they are related at p (no   *)
(* layout and no encoding of V is used), and the bound h is explicit:        *)
(* beal_cone_temp s p >= -(abs(p$1) * (abs lo + abs hi) + abs(p$2)) on the   *)
(* sector (lo, hi for beal_cone_sector_lo si, beal_cone_sector_hi si), and h *)
(* is minus the sum of these bounds over the finite support of V (no         *)
(* compactness). The tap of f is split into the taps of the coordinates      *)
(* (BEAL_CONE_PROOF_TAPS_SPLIT, RH_VIEW_REL_OF_NOT_MEM), which are added one *)
(* by one (BEAL_CONE_PROOF_PRICE_FREE_SUM_BODY with the price                *)
(* \v. beal_cone_body_cost L Y v A over the finite set of sites of the       *)
(* view), each step by BEAL_CONE_PROOF_COST_TAPS_EQ at S = {p} with          *)
(* BEAL_CONE_TOP_TEMP_SINGLETON; BEAL_CONE_PROOF_COST_MONO gives the other   *)
(* inequality.                                                               *)
(* Inputs: Beal/beal_cone_concentration.ml (BEAL_CONE_PROOF_KRAFT,           *)
(* _CONCENTRATION); through it Beal/beal_cone_deficit.ml,                    *)
(* Beal/beal_cone_projection.ml (word, words, the lemmas on powers,          *)
(* BEAL_CONE_PROOF_ORD_BATCH_LE), Beal/beal_cone_limit.ml                    *)
(* (BEAL_CONE_PROOF_TENDSTO_DELTA, _COST_MONO), Beal/beal_cone_back.ml       *)
(* (BEAL_CONE_PROOF_FREE_REAR, _PRICE_FREE_SUM_BODY),                        *)
(* Beal/beal_cone_mix.ml (BEAL_CONE_PROOF_ORD_TAPS_IMAGE),                   *)
(* Beal/beal_cone_rear.ml (beal_cone_proof_tail,                             *)
(* BEAL_CONE_PROOF_WIDTH_TAIL_SUB, _WIDTH_MONO), Beal/beal_cone_hold.ml.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_concentration.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The width increment against the rear sites.                               *)
(* ------------------------------------------------------------------------- *)

let beal_cone_proof_diff = new_definition
 `beal_cone_proof_diff (si:beal_sector) (S:real^2->bool) (tt:real^2->bool)
                       (r:real) =
    tr_tensor_flat_width ((S UNION tt) UNION beal_cone_proof_tail si r) -
    tr_tensor_flat_width (S UNION beal_cone_proof_tail si r)`;;

let BEAL_CONE_PROOF_DIFF_NONNEG = prove
 (`!si S tt r.
        FINITE S /\ FINITE tt ==> &0 <= beal_cone_proof_diff si S tt r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_proof_diff; REAL_SUB_LE] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_WIDTH_MONO; FINITE_UNION; BEAL_CONE_PROOF_TAIL_FINITE;
    BEAL_CONE_PROOF_TAIL_NE]);;

let BEAL_CONE_PROOF_DIFF_LIMIT = prove
 (`!si S tt.
        FINITE S /\ ~(S = {}) /\ FINITE tt
        ==> ((\r. beal_cone_proof_diff si S tt r)
             ---> beal_cone_sector_w si (S UNION tt) - beal_cone_sector_w si S)
            at_posinfinity`,
  ASM_SIMP_TAC[beal_cone_proof_diff; BEAL_CONE_PROOF_WIDTH_TAIL_SUB; FINITE_UNION;
    EMPTY_UNION]);;

(* Ordinary bound on a projection. Pay width difference with tail, since     *)
(* there's a free rear copy. Use only the label image on the projection      *)
let BEAL_CONE_PROOF_ORD_DIFF = prove
 (`!(L:beal_pm) X Z b R si S (f:idx->B) tt r e.
        beal_cone_price_model L /\ FINITE X /\ FINITE Z /\ ~(Z = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ FINITE S /\
        (!z. z IN Z ==> e z IN X) /\
        beal_cone_env_typed (beal_cone_rows_env R) si f /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt /\ &0 <= r /\
        (!z z'. z IN Z /\ z' IN Z /\ e z = e z' ==> z = z')
        ==> beal_cone_body_ord L Z
              (beal_cone_body_comap L X Z
                 (beal_cone_body_backed L X
                    (beal_cone_body_add L X b (beal_cone_body_taps L X tt f))
                    R r) e) <=
            beal_cone_body_ord L Z
              (beal_cone_body_comap L X Z (beal_cone_body_backed L X b R r) e) +
            beal_cone_proof_diff si S tt r *
            lib_rlog(&(CARD (IMAGE (\z. f (e z)) Z)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `V = beal_cone_body_view (L:beal_pm) X (beal_cone_rows_backs R r)` THEN
  ABBREV_TAC `ts = beal_cone_body_taps (L:beal_pm) X S (f:idx->B)` THEN
  ABBREV_TAC `tT = beal_cone_body_taps (L:beal_pm) X tt (f:idx->B)` THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X V /\ beal_cone_body L X ts /\
    beal_cone_body L X tT /\ beal_cone_proof_holds L X V V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_TAPS;
     BEAL_CONE_PROOF_HOLDS_VIEW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_cone_body_backed] THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X (beal_cone_body_add L X b V) /\
    beal_cone_body_sep L X (beal_cone_body_add L X b V) /\
    beal_cone_proof_holds L X (beal_cone_body_add L X b V) V /\
    beal_cone_proof_holds L X (beal_cone_body_add L X b V) ts`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_BACKED; beal_cone_body_backed;
     BEAL_CONE_PROOF_HOLDS_LEFT; BEAL_CONE_PROOF_HOLDS_RIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_add (L:beal_pm) X (beal_cone_body_add L X b tT) V =
    beal_cone_body_add L X (beal_cone_body_add L X b V) tT`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM];
    ALL_TAC] THEN
  ABBREV_TAC `c = beal_cone_body_add (L:beal_pm) X b V` THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD] THEN
  SUBGOAL_THEN
   `beal_cone_body_comap (L:beal_pm) X Z tT e =
      beal_cone_body_taps L Z tt (\z. (f:idx->B) (e z)) /\
    beal_cone_body_comap (L:beal_pm) X Z ts e =
      beal_cone_body_taps L Z S (\z. (f:idx->B) (e z))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tT"; "ts"] THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAPS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) Z (beal_cone_body_comap L X Z c e) /\
    beal_cone_body_sep L Z (beal_cone_body_comap L X Z c e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_SEP_COMAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Z:idx->bool`; `X:idx->bool`;
    `beal_cone_body_comap (L:beal_pm) X Z c e`; `R:beal_rows`; `r:real`;
    `e:idx->idx`; `si:beal_sector`; `f:idx->B`] BEAL_CONE_PROOF_FREE_REAR) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_HOLDS_COMAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Z:idx->bool`;
    `beal_cone_body_add (L:beal_pm) Z (beal_cone_body_comap L X Z c e)
       (beal_cone_body_taps L Z (beal_cone_proof_tail si r)
          (\x. (f:idx->B) (e x)))`;
    `\z:idx. (f:idx->B) (e z)`;
    `S UNION beal_cone_proof_tail si r`; `tt:real^2->bool`]
   BEAL_CONE_PROOF_ORD_TAPS_IMAGE) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT; FINITE_UNION;
               BEAL_CONE_PROOF_TAIL_FINITE; EMPTY_UNION;
               BEAL_CONE_PROOF_TAIL_NE; BEAL_CONE_BODY_TAPS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_UNION; BEAL_CONE_BODY_ADD;
     BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_PROOF_HOLDS_RIGHT;
     BEAL_CONE_PROOF_HOLDS_LEFT; BEAL_CONE_PROOF_HOLDS_TAPS; BEAL_CONE_BODY_TAPS;
       BEAL_CONE_PROOF_HOLDS_COMAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Z:idx->bool`;
    `beal_cone_body_add (L:beal_pm) Z (beal_cone_body_comap L X Z c e)
       (beal_cone_body_taps L Z tt (\z. (f:idx->B) (e z)))`;
    `beal_cone_body_add (L:beal_pm) Z
       (beal_cone_body_add L Z (beal_cone_body_comap L X Z c e)
          (beal_cone_body_taps L Z (beal_cone_proof_tail si r)
             (\x. (f:idx->B) (e x))))
       (beal_cone_body_taps L Z tt (\z. (f:idx->B) (e z)))`]
   BEAL_CONE_PROOF_ORD_MONO) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_TAPS;
    BEAL_CONE_PROOF_TAIL_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_LE_ADD;
      BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_proof_diff] THEN
  SUBGOAL_THEN
   `(S UNION beal_cone_proof_tail si r) UNION tt =
    (S UNION tt) UNION beal_cone_proof_tail si r`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Copies that do not raise the top temperature are free.                    *)
(* ------------------------------------------------------------------------- *)

(* The law BEAL_CONE_COSTS_COST_TAPS_EQ of Beal/beal_cone.ml *)
let BEAL_CONE_PROOF_COST_TAPS_EQ = prove
 (`!(L:beal_pm) X b A si S (f:idx->B) tt.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\ FINITE S /\
        beal_cone_body_sep L X b /\ beal_cone_env_typed A si f /\
        ~(S = {}) /\
        beal_cone_body_add L X b (beal_cone_body_taps L X S f) SUBSET b /\
        FINITE tt /\
        (!s a. s IN beal_cone_sector_set si /\ a IN tt
               ==> beal_cone_temp s a <= beal_cone_top_temp S s)
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) A =
            beal_cone_body_cost L X b A`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  ABBREV_TAC `c = beal_cone_body_add (L:beal_pm) X b
                    (beal_cone_body_taps L X tt (f:idx->B))` THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X c /\ beal_cone_body_sep L X c /\ b SUBSET c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_ADD_RIGHT;
     BEAL_CONE_BODY_LE_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_CONE_PROOF_COST_MONO; BEAL_CONE_ROWS_ENV]] THEN
  SUBGOAL_THEN
   `beal_cone_sector_w si (S UNION tt) = beal_cone_sector_w si S`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_cone_sector_w] THEN
    MATCH_MP_TAC BEAL_CONE_SECTOR_WIDTH_CONGR THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_LE; BEAL_CONE_LE_TOP_TEMP];
      MATCH_MP_TAC BEAL_CONE_TOP_TEMP_MONO THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  REWRITE_TAC[REAL_ARITH `&0 <= y - x <=> x - y <= &0`] THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\r. beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X c R r) -
         beal_cone_body_ord L X (beal_cone_body_backed L X b R r)`;
    `\r. beal_cone_proof_diff si S tt r *
         lib_rlog(&(CARD (IMAGE (f:idx->B) X)))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_TENDSTO_DELTA; TRIVIAL_LIMIT_AT_POSINFINITY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_DIFF_LIMIT; REALLIM_RMUL];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  MP_TAC(INST [`X:idx->bool`,`Z:idx->bool`; `\x:idx. x`,`e:idx->idx`]
    (SPEC_ALL BEAL_CONE_PROOF_ORD_DIFF)) THEN
  ASM_SIMP_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_COMAP_ID;
               BEAL_CONE_BODY_BACKED; ETA_AX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cross entropy bound.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_BATCH_DIFF = prove
 (`!(L:beal_pm) X b R si S (f:idx->B) tt r n s.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ FINITE S /\
        beal_cone_env_typed (beal_cone_rows_env R) si f /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt /\ &0 <= r /\
        s SUBSET ixpow X n /\ ~(s = {})
        ==> beal_cone_body_ord L s
              (beal_cone_body_batch L X
                 (beal_cone_body_backed L X
                    (beal_cone_body_add L X b (beal_cone_body_taps L X tt f))
                    R r) n s) <=
            beal_cone_body_ord L s
              (beal_cone_body_batch L X (beal_cone_body_backed L X b R r) n s) +
            beal_cone_proof_diff si S tt r *
            lib_rlog(&(CARD (IMAGE (beal_cone_proof_word f n) s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_WORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X (beal_cone_body_taps L X tt (f:idx->B)) /\
    beal_cone_body L X (beal_cone_body_taps L X S f)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_BATCH_POWER; BEAL_CONE_BODY_BACKED;
               BEAL_CONE_PROOF_POWER_BACKED; BEAL_CONE_PROOF_POWER_ADD;
               BEAL_CONE_PROOF_POWER_TAPS; BEAL_CONE_BODY_ADD] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `s:idx->bool`;
    `beal_cone_proof_power (L:beal_pm) X b n`;
    `beal_cone_proof_words R n`; `si:beal_sector`; `S:real^2->bool`;
    `beal_cone_proof_word (f:idx->B) n`; `tt:real^2->bool`; `r:real`;
    `\x:idx. x`] BEAL_CONE_PROOF_ORD_DIFF) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; BEAL_CONE_PROOF_POWER; BEAL_CONE_PROOF_WORDS_TYPED;
    FINITE_SUBSET; BEAL_CONE_PROOF_HOLDS_POWER; BEAL_CONE_PROOF_POWER_TAPS]);;

(* A real bounded by a * ((1 + e) * c) + e for every e > 0 is bounded by     *)
(* a * c (for BEAL_CONE_PROOF_COST_ENTROPY)                                  *)
let BEAL_CONE_PROOF_LE_OF_FORALL_EPS = prove
 (`!x a cc. (!e. &0 < e ==> x <= a * ((&1 + e) * cc) + e) ==> x <= a * cc`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN
  EXISTS_TAC `abs(a * cc) + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  MP_TAC(SPECL [`e:real`; `a * cc:real`; `abs(a * cc)`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_CONE_PROOF_COST_ENTROPY = prove
 (`!(L:beal_pm) X (Y:B->bool) b R si S f tt c.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ (!x. x IN X ==> f x IN Y) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ FINITE S /\
        beal_cone_body_sep L X b /\
        beal_cone_env_typed (beal_cone_rows_env R) si f /\
        ~(S = {}) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt /\
        sum Y (\y. exp(--(c y))) <= &1
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f))
              (beal_cone_rows_env R) <=
            beal_cone_body_cost L X b (beal_cone_rows_env R) +
            (beal_cone_sector_w si (S UNION tt) - beal_cone_sector_w si S) *
            (sum X (\x. c (f x)) / &(CARD X))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X
      (beal_cone_body_add L X b (beal_cone_body_taps L X tt (f:idx->B))) /\
    beal_cone_body_sep L X
      (beal_cone_body_add L X b (beal_cone_body_taps L X tt (f:idx->B)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAPS;
                 BEAL_CONE_BODY_SEP_ADD_RIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN Y ==> &0 <= (c:B->real) y` ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{y:B}`; `Y:B->bool`; `\y:B. exp(--(c y))`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; SUM_SING; REAL_EXP_POS_LE] THEN ASM_SMT_TAC[REAL_EXP_0;
      REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a <= b + c <=> a - b <= c`] THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_LE_OF_FORALL_EPS THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\r. beal_cone_body_ord (L:beal_pm) X
           (beal_cone_body_backed L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt (f:idx->B)))
              R r) -
         beal_cone_body_ord L X (beal_cone_body_backed L X b R r)`;
    `\r. beal_cone_proof_diff si S tt r *
         ((&1 + eps) * (sum X (\x. (c:B->real) (f x)) / &(CARD (X:idx->bool)))) +
         eps`] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_TENDSTO_DELTA; TRIVIAL_LIMIT_AT_POSINFINITY] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_PROOF_DIFF_LIMIT; REALLIM_RMUL; REALLIM_ADD; REALLIM_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_body_add (L:beal_pm) X b (beal_cone_body_taps L X tt (f:idx->B))`;
    `R:beal_rows`; `eps:real`] BEAL_CONE_PROOF_CONCENTRATION) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `r0:real`) THEN EXISTS_TAC `max r0 (&0)` THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `s:idx->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE (s:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `Y:B->bool`; `IMAGE (beal_cone_proof_word (f:idx->B) n) s`;
    `\z:num->B. z`; `c:B->real`; `&0`;
    `&n * (&1 + eps) * (sum X (\x. (c:B->real) (f x)) / &(CARD (X:idx->bool)))`]
   BEAL_CONE_PROOF_KRAFT) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; REAL_EXP_0; REAL_MUL_RZERO;
               REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_PROOF_WORD; TR_TENSOR_PRICE_POWER_IXPOW_APP];
      ASM_SMT_TAC[BEAL_CONE_PROOF_WORD; BEAL_CONE_PROOF_WORD_EQ];
      TRANS_TAC REAL_LE_TRANS
       `sum {i:num | i < n}
            (\i. (\x. (c:B->real) (f x)) (ixapp {i:num | i < n} w i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        SIMP_TAC[IN_ELIM_THM; BEAL_CONE_PROOF_WORD];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_BATCH_DIFF) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_ORD_BATCH_LE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_proof_diff si S tt r`;
    `lib_rlog(&(CARD (IMAGE (beal_cone_proof_word (f:idx->B) n) s)))`;
    `&n * (&1 + eps) * (sum X (\x. (c:B->real) (f x)) / &(CARD (X:idx->bool)))`]
   REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_DIFF_NONNEG] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x - e <= y + d ==> x - y <= d + e`) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  ASM_REAL_ARITH_TAC);;

(* The law BEAL_CONE_COSTS_COST_TAPS_LE of Beal/beal_cone.ml *)
let BEAL_CONE_PROOF_COST_TAPS_LE = prove
 (`!(L:beal_pm) X b A si S (f:idx->B) tt c.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\ FINITE S /\
        beal_cone_body_sep L X b /\ beal_cone_env_typed A si f /\
        ~(S = {}) /\
        beal_cone_body_add L X b (beal_cone_body_taps L X S f) SUBSET b /\
        FINITE tt /\
        (!y. FINITE y /\ y SUBSET IMAGE f X
             ==> sum y (\z. exp(--(c z))) <= &1)
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) A <=
            beal_cone_body_cost L X b A +
            (beal_cone_sector_w si (S UNION tt) - beal_cone_sector_w si S) *
            (sum X (\x. c (f x)) / &(CARD X))`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_COST_ENTROPY THEN
  ASM_SMT_TAC[FINITE_IMAGE; FUN_IN_IMAGE; beal_cone_proof_holds]);;

(* ------------------------------------------------------------------------- *)
(* Cold taps below a separating view.                                        *)
(* ------------------------------------------------------------------------- *)

(* Below a separating view, each view-observation taps for free (the law     *)
(* BEAL_CONE_COSTS_FREE_LOW of Beal/beal_cone.ml)                            *)
let BEAL_CONE_PROOF_FREE_LOW = prove
 (`!(L:beal_pm) X b si.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b
        ==> ?h. !Y A f c tt.
                FINITE Y /\ ~(Y = {}) /\ beal_cone_env_carrier A = Y /\
                (!y. y IN Y ==> f y IN X) /\
                beal_cone_env_typed A si f /\ beal_cone_body L Y c /\
                beal_cone_body_sep L Y
                  (beal_cone_body_add L Y c (beal_cone_body_comap L X Y b f)) /\
                FINITE tt /\
                (!a s. a IN tt /\ s IN beal_cone_sector_set si
                       ==> beal_cone_temp s a <= h)
                ==> beal_cone_body_cost L Y
                      (beal_cone_body_add L Y
                         (beal_cone_body_add L Y c
                            (beal_cone_body_comap L X Y b f))
                         (beal_cone_body_taps L Y tt f)) A =
                    beal_cone_body_cost L Y
                      (beal_cone_body_add L Y c
                         (beal_cone_body_comap L X Y b f)) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_body_sep]) THEN
  REWRITE_TAC[beal_cone_body_encodes] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p x y. x IN X /\ y IN X
            ==> ({z | rh_view_rel (V:(real^2)view) p x z} =
                 {z | rh_view_rel V p y z} <=>
                 rh_view_rel V p x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_VIEW_REFL; RH_VIEW_SYMM; RH_VIEW_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. beal_cone_proof_holds (L:beal_pm) X b
          (beal_cone_body_taps L X {p}
             (\x. {z | rh_view_rel (V:(real^2)view) p x z}))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_MONO THEN
    EXISTS_TAC `beal_cone_body_view (L:beal_pm) X V` THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; FINITE_SING;
      beal_cone_proof_holds; beal_cone_body_taps; BEAL_CONE_BODY_VIEW_MONO;
      RH_VIEW_REL_COPIES; RH_VIEW_LE_DEF; RH_VIEW_REL_IN];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = \p:real^2. abs(p$1) * (abs(beal_cone_sector_lo si) +
                               abs(beal_cone_sector_hi si)) + abs(p$2)` THEN
  SUBGOAL_THEN `!p:real^2. &0 <= B p` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p s. s IN beal_cone_sector_set si ==> --((B:real^2->real) p) <= beal_cone_temp s p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[beal_cone_sector_set; IN_REAL_INTERVAL; beal_cone_temp] THEN
    STRIP_TAC THEN EXPAND_TAC "B" THEN
    SUBGOAL_THEN
     `abs((p:real^2)$1 * s) <=
      abs(p$1) * (abs(beal_cone_sector_lo si) + abs(beal_cone_sector_hi si))`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN rh_view_supp (V:(real^2)view)
        ==> (B:real^2->real) p <= sum (rh_view_supp V) B`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_DELETE; RH_VIEW_FINITE_SUPP; SUM_POS_LE];
    ALL_TAC] THEN
  EXISTS_TAC `--(sum (rh_view_supp (V:(real^2)view)) (B:real^2->real))` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_BODY_COMAP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `c' = beal_cone_body_add (L:beal_pm) Y c (beal_cone_body_comap L X Y b f)` THEN
  SUBGOAL_THEN `beal_cone_body (L:beal_pm) Y c'` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:idx->idx->bool. beal_cone_body (L:beal_pm) Y (beal_cone_body_taps L Y tt g)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_CONE_PROOF_COST_MONO; BEAL_CONE_BODY_ADD;
      BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_TAPS]] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `tt:real^2->bool`; `f:idx->idx`;
     `rh_view_supp (V:(real^2)view)`;
     `\(p:real^2) (y:idx). {z | rh_view_rel (V:(real^2)view) p (f y) z}`]
     BEAL_CONE_PROOF_TAPS_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_FINITE_SUPP; RH_VIEW_REL_OF_NOT_MEM];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`;
     `\v:beal_body. beal_cone_body_cost (L:beal_pm) Y v A`; `c':beal_body`;
     `rh_view_supp (V:(real^2)view)`;
     `\p:real^2. beal_cone_body_taps (L:beal_pm) Y tt
                   (\y:idx. {z | rh_view_rel (V:(real^2)view) p (f y) z})`]
     BEAL_CONE_PROOF_PRICE_FREE_SUM_BODY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RH_VIEW_FINITE_SUPP] THEN
  MAP_EVERY X_GEN_TAC [`p:real^2`; `d:beal_body`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_COST_TAPS_EQ THEN MAP_EVERY EXISTS_TAC [`si:beal_sector`;
    `{p:real^2}`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT; FINITE_SING;
               NOT_INSERT_EMPTY; BEAL_CONE_TOP_TEMP_SINGLETON] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_POST];
    REWRITE_TAC[GSYM beal_cone_proof_holds] THEN
      MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_RIGHT THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; FINITE_SING] THEN
      EXPAND_TAC "c'" THEN MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_LEFT THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; FINITE_SING] THEN
      MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `Y:idx->bool`; `b:beal_body`;
         `beal_cone_body_taps (L:beal_pm) X {p:real^2}
            (\x:idx. {z | rh_view_rel (V:(real^2)view) p x z})`;
         `f:idx->idx`] BEAL_CONE_PROOF_HOLDS_COMAP) THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; FINITE_SING; BEAL_CONE_BODY_COMAP_TAPS];
    ASM_SMT_TAC[]]);;

type_invention_error := false;;
