(* ========================================================================= *)
(* Comparing actual splits with linear cuts (lemma Comparison of the two     *)
(* computations of the ERH paper), before dividing by powers of gamma. Up to *)
(* the maximal degree the discrepancies between the run of the formula on    *)
(* actual splits and on linear cuts stay off the target region, so with the  *)
(* correction formula in the linear model the trace output agrees with the   *)
(* scaled bit times anchor at endpoints and vanishes on the rest of the band *)
(* (RH_CLOCK_TAG_SPEED_TRACE_TAG), inside the virtual spectral algebra.      *)
(*                                                                           *)
(* Encoding (RH/rh_clock_tag_correction.ml, RH/rh_clock_integer_run.ml and   *)
(* the files they load).                                                     *)
(*  - A spectral algebra of level m over k is the data (k, A, alg, spec)     *)
(*    with rh_spectral_algebra k m A alg spec; the scalar action c x is      *)
(*    ring_mul A (alg c) x, and the powers of gamma are ring_pow k gm n      *)
(*    (the variable is gm: gamma is a HOL constant).                         *)
(*  - The cells are a finite set Cs:C->bool, a scene is                      *)
(*    s:(C)rh_clock_tag_scene, the speed data are forward, target with       *)
(*    rh_clock_tag_speed p Cs s forward target, and the cuts are proj with   *)
(*    rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj,    *)
(*    as in RH_CLOCK_TAG_SPEED_CORRECTION.                                   *)
(*  - The hold condition of the trace is rh_clock_tag_safe_hold s spec m i   *)
(*    x (spec m x is contained in rh_clock_tag_scene_safe s i). The allowed  *)
(*    discrepancy at n is rh_clock_tag_speed_errors A spec m target n, the   *)
(*    elements confined to the complement of target n                        *)
(*    (rh_clock_tag_confined); RH_CLOCK_TAG_COMPARE_ERRORS_MONO,             *)
(*    _SPLIT_ERROR, _BLOCK_ERROR and _RUN_ERROR are internal.                *)
(*  - That f is a correction formula is rh_clock_is_correction p Cs          *)
(*    (rh_clock_tag_scene_time s) f (:B->B), at the ring type of             *)
(*    RH_CLOCK_TAG_SPEED_CORRECTION; the trace over the commutative ring A   *)
(*    is rh_clock_trace A Cs hold u y f (rh_clock_tag_scene_ends s) r; the   *)
(*    complement of a set S of momenta is (:momentum) DIFF S.                *)
(* RH_CLOCK_TAG_SPEED_TRACE_TAG assumes rh_clock_params p, the spectral      *)
(* algebra, speed and cut predicates, gm in the carrier of k and y in the    *)
(* carrier of A.                                                             *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_tag_correction.ml";;
needs "RH/rh_clock_integer_run.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spectral confinement by the walls, and the allowed discrepancy.           *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_safe_hold = new_definition
 `rh_clock_tag_safe_hold (s:(C)rh_clock_tag_scene)
                         (spec:num->B->momentum->bool) (m:num) (i:C) (x:B) <=>
    spec m x SUBSET rh_clock_tag_scene_safe s i`;;

let rh_clock_tag_speed_errors = new_definition
 `rh_clock_tag_speed_errors (A:B ring) (spec:num->B->momentum->bool) (m:num)
                            (target:num->momentum->bool) (n:num) =
    rh_clock_tag_confined A spec m ((:momentum) DIFF target n)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: speed, cut and confinement facts, the discrepancies      *)
(* (RH_CLOCK_TAG_COMPARE_SPLIT_ERROR, _BLOCK_ERROR, _RUN_ERROR), and the     *)
(* holding of a run.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_COMPARE_SPEED = prove
 (`!p (Cs:C->bool) s forward target.
        rh_clock_tag_speed p Cs s forward target
        ==> FINITE (rh_clock_tag_scene_ends s) /\
            rh_clock_tag_scene_ends s SUBSET Cs /\
            (!a b. a <= b ==> target b SUBSET target a) /\
            rh_clock_tag_scene_endpoint s SUBSET target (2 * rh_clock_params_k p) /\
            (!n P Q R.
                n < 2 * rh_clock_params_k p /\ rh_momentum_sums_to Q P R /\
                Q IN rh_clock_tag_scene_letter s /\ R IN target (n + 1)
                ==> P IN target n) /\
            (!i j P.
                i IN Cs /\ j IN Cs /\ P IN target 0 /\
                P IN rh_clock_tag_scene_safe s i /\ P IN rh_clock_tag_scene_cone s j
                ==> i = j) /\
            (!i P.
                i IN Cs /\ P IN rh_clock_tag_scene_endpoint s /\
                P IN rh_clock_tag_scene_cone s i
                ==> i IN rh_clock_tag_scene_ends s) /\
            (!i P.
                P IN rh_clock_tag_scene_rest s /\ i IN rh_clock_tag_scene_ends s
                ==> ~(P IN rh_clock_tag_scene_safe s i))`,
  ASM_SMT_TAC[rh_clock_tag_speed; rh_clock_tag_scene_valid]);;

let RH_CLOCK_TAG_COMPARE_CUTS = prove
 (`!(k:K ring) (A:B ring) alg spec (Cs:C->bool) cone proj.
        rh_clock_tag_cuts k A alg spec Cs cone proj
        ==> FINITE Cs /\
            (!i x. i IN Cs /\ x IN ring_carrier A ==> proj i x IN ring_carrier A) /\
            (!i x y. i IN Cs /\ x IN ring_carrier A /\ y IN ring_carrier A
                     ==> proj i (ring_add A x y) = ring_add A (proj i x) (proj i y)) /\
            (!i x y. i IN Cs /\ x IN ring_carrier A /\ y IN ring_carrier A
                     ==> proj i (ring_sub A x y) = ring_sub A (proj i x) (proj i y)) /\
            (!i (t:J->bool) f.
                i IN Cs /\ FINITE t /\ (!j. j IN t ==> f j IN ring_carrier A)
                ==> proj i (ring_sum A t f) = ring_sum A t (\j. proj i (f j))) /\
            (!x. x IN ring_carrier A ==> ring_sum A Cs (\i. proj i x) = x) /\
            (!i r x. i IN Cs /\ x IN ring_carrier A
                     ==> spec r (proj i x) SUBSET spec r x INTER cone i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_tag_cuts] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i IN Cs
        ==> (!x. x IN ring_carrier A ==> (proj:C->B->B) i x IN ring_carrier A) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> proj i (ring_add A x y) = ring_add A (proj i x) (proj i y)) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> proj i (ring_sub A x y) = ring_sub A (proj i x) (proj i y)) /\
            group_homomorphism (ring_additive_group A,ring_additive_group A) (proj i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_MODHOM; module_homomorphism; algebra_module];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RH_CLOCK_TAG_CUTS_HOM_SUM]);;

let RH_CLOCK_TAG_COMPARE_SPEED_UNIQUE = prove
 (`!p (Cs:C->bool) s forward target i j P.
        rh_clock_tag_speed p Cs s forward target /\
        i IN Cs /\ j IN Cs /\ P IN target 0 /\
        P IN rh_clock_tag_scene_safe s i /\ P IN rh_clock_tag_scene_cone s j
        ==> i = j`,
  SMT_TAC[RH_CLOCK_TAG_COMPARE_SPEED]);;

let RH_CLOCK_TAG_COMPARE_SPEED_STEP = prove
 (`!p (Cs:C->bool) s forward target n P Q R.
        rh_clock_tag_speed p Cs s forward target /\
        n < 2 * rh_clock_params_k p /\ rh_momentum_sums_to Q P R /\
        Q IN rh_clock_tag_scene_letter s /\ R IN target (n + 1)
        ==> P IN target n`,
  SMT_TAC[RH_CLOCK_TAG_COMPARE_SPEED]);;

let RH_CLOCK_TAG_COMPARE_CONF_ZERO = prove
 (`!(k:K ring) m (A:B ring) alg spec i S.
        rh_spectral_algebra k m A alg spec
        ==> ring_0 A IN rh_clock_tag_confined A spec i S`,
  SMT_TAC[RH_CLOCK_TAG_CONFINED]);;

let RH_CLOCK_TAG_COMPARE_CONF_ADD = prove
 (`!(k:K ring) m (A:B ring) alg spec i S x y.
        rh_spectral_algebra k m A alg spec /\
        x IN rh_clock_tag_confined A spec i S /\
        y IN rh_clock_tag_confined A spec i S
        ==> ring_add A x y IN rh_clock_tag_confined A spec i S`,
  SMT_TAC[RH_CLOCK_TAG_CONFINED]);;

let RH_CLOCK_TAG_COMPARE_CONF_SUB = prove
 (`!(k:K ring) m (A:B ring) alg spec i S x y.
        rh_spectral_algebra k m A alg spec /\
        x IN rh_clock_tag_confined A spec i S /\
        y IN rh_clock_tag_confined A spec i S
        ==> ring_sub A x y IN rh_clock_tag_confined A spec i S`,
  SMT_TAC[RH_CLOCK_TAG_CONFINED]);;

let RH_CLOCK_TAG_COMPARE_CONF_MUL = prove
 (`!(k:K ring) m (A:B ring) alg spec i S c x.
        rh_spectral_algebra k m A alg spec /\ c IN ring_carrier k /\
        x IN rh_clock_tag_confined A spec i S
        ==> ring_mul A (alg c) x IN rh_clock_tag_confined A spec i S`,
  SMT_TAC[RH_CLOCK_TAG_CONFINED]);;

let RH_CLOCK_TAG_COMPARE_CONF_SUM = prove
 (`!(k:K ring) m (A:B ring) alg spec i S (t:J->bool) f.
        rh_spectral_algebra k m A alg spec /\ FINITE t /\
        (!j. j IN t ==> f j IN rh_clock_tag_confined A spec i S)
        ==> ring_sum A t f IN rh_clock_tag_confined A spec i S`,
  SMT_TAC[RH_CLOCK_TAG_CONFINED]);;

let RH_CLOCK_TAG_COMPARE_ERRORS_MONO = prove
 (`!p (Cs:C->bool) s forward target (A:B ring) spec m a b.
        rh_clock_tag_speed p Cs s forward target /\ a <= b
        ==> rh_clock_tag_speed_errors A spec m target a SUBSET
            rh_clock_tag_speed_errors A spec m target b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_COMPARE_SPEED) THEN
  SUBGOAL_THEN `(target:num->momentum->bool) b SUBSET target a` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_clock_tag_speed_errors; rh_clock_tag_confined; SUBSET; IN_ELIM_THM;
              IN_DIFF; IN_UNIV] THEN
  MESON_TAC[]);;

let RH_CLOCK_TAG_COMPARE_SPLIT_ERROR = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj y ys i.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        rh_clock_is_split A Cs
          (rh_clock_tag_safe_hold s spec (rh_clock_params_m p)) y ys /\
        i IN Cs
        ==> ring_sub A (proj i y) (ys i) IN
            rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_COMPARE_CUTS)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_is_split]) THEN
  UNDISCH_TAC `ring_sum A Cs (ys:C->B) = y` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[rh_clock_tag_speed_errors] THEN
  SUBGOAL_THEN
   `!a b. a IN Cs /\ b IN Cs /\ ~(b = a)
          ==> (proj:C->B->B) a (ys b) IN
              rh_clock_tag_confined A spec (rh_clock_params_m p)
                ((:momentum) DIFF target 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV] THEN X_GEN_TAC `P:momentum` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:momentum) IN spec (rh_clock_params_m p) ((ys:C->B) b) /\
      P IN rh_clock_tag_scene_cone s (a:C)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN `(P:momentum) IN rh_clock_tag_scene_safe s (b:C)` ASSUME_TAC THENL
     [ASM_MESON_TAC[rh_clock_tag_safe_hold; SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_TAG_COMPARE_SPEED_UNIQUE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_SUB; RH_CLOCK_TAG_COMPARE_CONF_SUM; RING_SUB_REFL;
    RH_CLOCK_TAG_COMPARE_CONF_ZERO; RH_CLOCK_TAG_COMPARE_CONF_SUB]);;

let RH_CLOCK_TAG_COMPARE_BLOCK_ERROR = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj
    x v u ys n i.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        x IN ring_carrier A /\ v IN ring_carrier A /\ u IN ring_carrier A /\
        rh_clock_is_split A Cs
          (rh_clock_tag_safe_hold s spec (rh_clock_params_m p))
          (ring_mul A u x) ys /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        n < 2 * rh_clock_params_k p /\
        ring_sub A v x IN
          rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target n /\
        i IN Cs
        ==> ring_sub A (proj i (ring_mul A u v)) (ys i) IN
            rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_COMPARE_CUTS)) THEN
  SUBGOAL_THEN `(ys:C->B) i IN ring_carrier A` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_is_split]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub A ((proj:C->B->B) i (ring_mul A u x)) (ys i) IN
    rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target (n + 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:rh_clock_params`; `Cs:C->bool`; `s:(C)rh_clock_tag_scene`;
                   `forward:num->momentum->bool`; `target:num->momentum->bool`;
                   `A:B ring`; `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                   `0`; `n + 1`] RH_CLOCK_TAG_COMPARE_ERRORS_MONO) THEN
    ASM_REWRITE_TAC[LE_0; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_TAG_COMPARE_SPLIT_ERROR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub A ((proj:C->B->B) i (ring_mul A u v)) (ys i) =
    ring_add A (proj i (ring_mul A u (ring_sub A v x)))
               (ring_sub A (proj i (ring_mul A u x)) (ys i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL] THEN CONV_TAC SYM_CONV THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_sub A ((proj:C->B->B) i (ring_mul A u x)) (ys i) IN
    rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target (n + 1)` THEN
  UNDISCH_TAC
   `ring_sub (A:B ring) v x IN
    rh_clock_tag_speed_errors A (spec:num->B->momentum->bool)
      (rh_clock_params_m p) target n` THEN
  REWRITE_TAC[rh_clock_tag_speed_errors] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_CONF_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
  ASM_REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET; IN_DIFF; IN_UNIV] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
  X_GEN_TAC `R:momentum` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(R:momentum) IN (spec:num->B->momentum->bool) (rh_clock_params_m p)
      (ring_mul (A:B ring) u (ring_sub A v x))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; IN_INTER; RING_MUL; RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `rh_clock_params_m p`; `u:B`;
                 `ring_sub (A:B ring) v x`; `R:momentum`] RH_SPECTRAL_ALGEBRA_SPEC_MUL) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:momentum` (X_CHOOSE_THEN `Y:momentum` STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Y:momentum) IN target (n:num)` MP_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_COMPARE_SPEED_STEP];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_sub (A:B ring) v x IN
               rh_clock_tag_confined A (spec:num->B->momentum->bool)
                 (rh_clock_params_m p) ((:momentum) DIFF target (n:num))` THEN
  ASM_SIMP_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET; IN_DIFF]);;

let RH_CLOCK_TAG_COMPARE_END_HOM = prove
 (`!(k:K ring) (A:B ring) alg f.
        field k /\ ring_homomorphism (k,A) alg /\
        f IN sring_carrier (rh_clock_tag_end k A alg)
        ==> (!x. x IN ring_carrier A ==> f x IN ring_carrier A) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> f (ring_sub A x y) = ring_sub A (f x) (f y)) /\
            (!(t:J->bool) g. FINITE t /\ (!j. j IN t ==> g j IN ring_carrier A)
                   ==> f (ring_sum A t g) = ring_sum A t (\j. f (g j)))`,
  ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY; RH_CLOCK_TAG_CORRECTION_MODHOM;
    RH_CLOCK_TAG_CUTS_HOM_SUM; module_homomorphism; algebra_module]);;

let RH_CLOCK_TAG_COMPARE_END_OF_INT = prove
 (`!(k:K ring) (A:B ring) alg x.
        field k /\ ring_homomorphism (k,A) alg /\ x IN ring_carrier A
        ==> !z. sring_of_int (rh_clock_tag_end k A alg) z x =
                ring_mul A (ring_of_int A z) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. sring_of_num (rh_clock_tag_end (k:K ring) A (alg:K->B)) n x =
        ring_mul A (ring_of_num A n) (x:B)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[sring_of_num; ring_of_num; RING_MUL_LZERO; RING_ADD_RDISTRIB;
                 RING_OF_NUM; RING_1; RING_MUL_LID; RH_CLOCK_TAG_END; RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_INT_CASES; SRING_OF_INT_CASES; RING_OF_INT_CASES; RING_MUL_LNEG; RING_OF_NUM;
    RH_CLOCK_TAG_CORRECTION_END_APPLY]);;

let RH_CLOCK_TAG_COMPARE_ACT_DIAG = prove
 (`!(k:K ring) (A:B ring) alg (Cs:C->bool) (v:C->B) i.
        field k /\ ring_homomorphism (k,A) alg /\ FINITE Cs /\
        (!j. j IN Cs ==> v j IN ring_carrier A) /\ i IN Cs
        ==> (!d. (!j. j IN Cs ==> d j IN sring_carrier (rh_clock_tag_end k A alg))
                 ==> ring_sum A Cs
                       (\j. rh_clock_matrix_diagonal (rh_clock_tag_end k A alg) Cs d
                              i j (v j)) = d i (v i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(d:C->B->B) i (v i) IN ring_carrier A` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum A Cs (\j. if j = (i:C) then (d:C->B->B) i ((v:C->B) i) else ring_0 A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY] THEN
      ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY];
      ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let RH_CLOCK_TAG_COMPARE_ACT_SINGLE = prove
 (`!(k:K ring) (A:B ring) alg (Cs:C->bool) (v:C->B) i.
        field k /\ ring_homomorphism (k,A) alg /\ FINITE Cs /\
        (!j. j IN Cs ==> v j IN ring_carrier A) /\ i IN Cs
        ==> (!dst src E.
                 dst IN Cs /\ src IN Cs /\
                 E IN sring_carrier (rh_clock_tag_end k A alg)
                 ==> ring_sum A Cs
                       (\j. rh_clock_matrix_single (rh_clock_tag_end k A alg) Cs
                              dst src E i j (v j)) =
                     if i = dst then E (v src) else ring_0 A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum A Cs (\j. if j = (src:C) then (if (i:C) = dst then (E:B->B) ((v:C->B) src)
                                           else ring_0 A)
                       else ring_0 A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY] THEN
    ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY];
    ASM_CASES_TAC `(i:C) = dst` THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_0; RH_CLOCK_TAG_CORRECTION_END_APPLY]]);;

let RH_CLOCK_TAG_COMPARE_ACT_ADD = prove
 (`!(k:K ring) (A:B ring) alg (Cs:C->bool) (v:C->B) i.
        field k /\ ring_homomorphism (k,A) alg /\ FINITE Cs /\
        (!j. j IN Cs ==> v j IN ring_carrier A) /\ i IN Cs
        ==> (!M N. M IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
                   N IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs
                   ==> ring_sum A Cs
                         (\j. rh_clock_matrix_add (rh_clock_tag_end k A alg) Cs M N
                                i j (v j)) =
                       ring_add A (ring_sum A Cs (\j. M i j (v j)))
                                  (ring_sum A Cs (\j. N i j (v j))))`,
  ASM_SIMP_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY; RH_CLOCK_MATRIX_APPLY; RING_SUM_ADD;
    RH_CLOCK_TAG_CORRECTION_MATRIX_IN_CARRIER]);;

let RH_CLOCK_TAG_COMPARE_ACT_MUL = prove
 (`!(k:K ring) (A:B ring) alg (Cs:C->bool) (v:C->B) i.
        field k /\ ring_homomorphism (k,A) alg /\ FINITE Cs /\
        (!j. j IN Cs ==> v j IN ring_carrier A) /\ i IN Cs
        ==> (!M N. M IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
                   N IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs
                   ==> ring_sum A Cs
                         (\j. rh_clock_matrix_mul (rh_clock_tag_end k A alg) Cs M N
                                i j (v j)) =
                       ring_sum A Cs (\l. M i l (ring_sum A Cs (\j. N l j (v j)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `Cs:C->bool`]
    RH_CLOCK_TAG_CORRECTION_MATRIX_IN_CARRIER) THEN
  REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum A Cs (\j. ring_sum A Cs (\l. (M:C->C->B->B) i l (N l j ((v:C->B) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
      ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_SUM_APPLY; SRING_MUL; RH_CLOCK_MATRIX_IN; RING_SUM_EQ;
        RH_CLOCK_TAG_CORRECTION_END_APPLY];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `(M:C->C->B->B) i l`]
      (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_COMPARE_END_HOM)) THEN
    ASM_SMT_TAC[RH_CLOCK_MATRIX_IN]);;

let RH_CLOCK_TAG_COMPARE_EVAL_IN = prove
 (`!(k:K ring) (A:B ring) alg spec (Cs:C->bool) cone proj (u:L->B) X e.
        field k /\ ring_homomorphism (k,A) alg /\
        rh_clock_tag_cuts k A alg spec Cs cone proj /\
        (!l. l IN X ==> u l IN ring_carrier A) /\ rh_clock_formula_over Cs X e
        ==> rh_clock_expr_eval (rh_clock_tag_end k A alg) Cs
              (\l. rh_clock_tag_end_mat A Cs proj (u l)) e IN
            rh_clock_matrix (rh_clock_tag_end k A alg) Cs`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_tag_end (k:K ring) (A:B ring) (alg:K->B)`; `Cs:C->bool`;
     `X:L->bool`;
     `\l. rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) proj ((u:L->B) l)`;
     `\l. if l IN X then rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) proj ((u:L->B) l)
          else rh_clock_matrix_zero (rh_clock_tag_end (k:K ring) A (alg:K->B)) Cs`;
     `e:(C,L)rh_clock_expr`] RH_CLOCK_TAG_CORRECTION_EVAL_CONG) THEN
  ASM_SMT_TAC[RH_CLOCK_EXPR_EVAL; rh_clock_tag_cuts; RH_CLOCK_MATRIX_OPS_IN;
    RH_CLOCK_TAG_END_MAT]);;

let RH_CLOCK_TAG_COMPARE_RUN_CARRIER = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> !X. rh_clock_formula_over c X e /\
                (!l. l IN X ==> letters l IN ring_carrier k) /\
                (!i. i IN c ==> x i IN ring_carrier k)
                ==> !i. i IN c ==> y i IN ring_carrier k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC rh_clock_run_INDUCT THEN
  ASM_SMT_TAC[rh_clock_formula_over; RING_MUL; RING_OF_INT; rh_clock_is_split; RING_0; RING_ADD]);;

let RH_CLOCK_TAG_COMPARE_SUB_ADD = prove
 (`!(A:B ring) a b c d.
        a IN ring_carrier A /\ b IN ring_carrier A /\
        c IN ring_carrier A /\ d IN ring_carrier A
        ==> ring_sub A (ring_add A a b) (ring_add A c d) =
            ring_add A (ring_sub A a c) (ring_sub A b d)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RH_CLOCK_TAG_COMPARE_RUN_ERROR = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj
    (u:L->B) X.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        (!l. l IN X ==> u l IN ring_carrier A) /\
        (!l. l IN X ==> spec (rh_clock_params_m p) (u l) SUBSET
                        rh_clock_tag_scene_letter s)
        ==> !e x y.
              rh_clock_run A Cs
                (rh_clock_tag_safe_hold s spec (rh_clock_params_m p)) u e x y
              ==> rh_clock_formula_over Cs X e /\
                  (!i. i IN Cs ==> x i IN ring_carrier A)
                  ==> !n v.
                        n + rh_clock_expr_deg (\l. 1) e <=
                        2 * rh_clock_params_k p /\
                        (!i. i IN Cs ==> v i IN ring_carrier A) /\
                        (!i. i IN Cs
                             ==> ring_sub A (v i) (x i) IN
                                 rh_clock_tag_speed_errors A spec
                                   (rh_clock_params_m p) target n)
                        ==> !i. i IN Cs
                                ==> ring_sub A
                                      (ring_sum A Cs
                                         (\j. rh_clock_expr_eval
                                                (rh_clock_tag_end k A alg) Cs
                                                (\l. rh_clock_tag_end_mat A Cs proj
                                                       (u l)) e i j (v j)))
                                      (y i) IN
                                    rh_clock_tag_speed_errors A spec
                                      (rh_clock_params_m p) target
                                      (n + rh_clock_expr_deg (\l. 1) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_COMPARE_CUTS)) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_END_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_RUN_STRONG_INDUCT THEN
  REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_eval; rh_clock_expr_deg] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REPEAT DISCH_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_TAG_COMPARE_ACT_DIAG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\i:C. if keep i then sring_of_int (rh_clock_tag_end (k:K ring) (A:B ring) alg) z
            else sring_0 (rh_clock_tag_end k A alg)`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SRING_OF_INT; SRING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ADD_CLAUSES; rh_clock_tag_speed_errors] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_TAG_COMPARE_END_OF_INT; GSYM RING_SUB_LDISTRIB; RING_OF_INT] THEN
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (ASSUME `ring_homomorphism (k:K ring,A:B ring) alg`))] THEN
      ASM_SMT_TAC[RH_CLOCK_TAG_COMPARE_CONF_MUL; RING_OF_INT; rh_clock_tag_speed_errors];
      ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO; RING_SUB_REFL; RING_0;
        RH_CLOCK_TAG_COMPARE_CONF_ZERO]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                   `Cs:C->bool`; `rh_clock_tag_scene_cone s:C->momentum->bool`;
                   `proj:C->B->B`; `(u:L->B) l`] RH_CLOCK_TAG_END_MAT) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_IN] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_TAG_COMPARE_ACT_SINGLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`dst:C`; `src:C`;
      `rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) proj ((u:L->B) l) dst src`]) THEN
    ASM_SMT_TAC[RH_CLOCK_TAG_COMPARE_BLOCK_ERROR; RING_SUB_REFL; RING_0; rh_clock_tag_speed_errors;
      RH_CLOCK_TAG_COMPARE_CONF_ZERO];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih1"))
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih2")) ASSUME_TAC)) THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                   `Cs:C->bool`; `rh_clock_tag_scene_cone s:C->momentum->bool`;
                   `proj:C->B->B`; `u:L->B`; `X:L->bool`]
      RH_CLOCK_TAG_COMPARE_EVAL_IN) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `f1:(C,L)rh_clock_expr` th) THEN
                         MP_TAC(SPEC `f2:(C,L)rh_clock_expr` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_TAG_COMPARE_ACT_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o lhand o snd)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EVERY_ASSUM(fun th ->
      try MP_TAC(SPEC `X:L->bool` (MATCH_MP RH_CLOCK_TAG_COMPARE_RUN_CARRIER th))
      with Failure _ -> ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_TAG_COMPARE_SUB_ADD; RING_SUM; rh_clock_tag_speed_errors] THEN
    MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_CONF_ADD THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[GSYM rh_clock_tag_speed_errors] THEN
    (CONJ_TAC THENL [REMOVE_THEN "ih1" MP_TAC; REMOVE_THEN "ih2" MP_TAC] THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `v:C->B`]) THEN
     ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
     DISCH_THEN(MP_TAC o SPEC `i:C`) THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
     MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_ERRORS_MONO THEN
     MAP_EVERY EXISTS_TAC [`p:rh_clock_params`; `Cs:C->bool`;
                           `s:(C)rh_clock_tag_scene`; `forward:num->momentum->bool`] THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC);
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih1"))
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih2"))) THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                   `Cs:C->bool`; `rh_clock_tag_scene_cone s:C->momentum->bool`;
                   `proj:C->B->B`; `u:L->B`; `X:L->bool`]
      RH_CLOCK_TAG_COMPARE_EVAL_IN) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `f1:(C,L)rh_clock_expr` th) THEN
                         MP_TAC(SPEC `f2:(C,L)rh_clock_expr` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `X:L->bool` o
      MATCH_MP RH_CLOCK_TAG_COMPARE_RUN_CARRIER o
      check (free_in `f2:(C,L)rh_clock_expr` o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_TAG_COMPARE_ACT_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o lhand o snd)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC
     `v' = \l. ring_sum A Cs
                 (\j. rh_clock_expr_eval (rh_clock_tag_end (k:K ring) A alg) Cs
                        (\l. rh_clock_tag_end_mat A Cs proj ((u:L->B) l)) f2 l j
                        ((v:C->B) j))` THEN
    SUBGOAL_THEN
     `!l. l IN Cs ==> ring_sub A ((v':C->B) l) (y l) IN
                     rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target
                       (n + rh_clock_expr_deg (\l:L. 1) (f2:(C,L)rh_clock_expr))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ih1" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
      [`n + rh_clock_expr_deg (\l:L. 1) (f2:(C,L)rh_clock_expr)`; `v':C->B`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; EXPAND_TAC "v'" THEN REWRITE_TAC[RING_SUM]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:C`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(n + a) + b = n + b + a:num`] THEN
    EXPAND_TAC "v'" THEN REWRITE_TAC[]]);;

let RH_CLOCK_TAG_COMPARE_RUN_HELD = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> !X. rh_clock_formula_over c X e /\
                (!l. l IN X ==> letters l IN ring_carrier k) /\
                (!i. i IN c ==> x i IN ring_carrier k) /\
                (!i. i IN c ==> hold i (x i)) /\
                (!i. i IN c ==> hold i (ring_0 k)) /\
                (!i u v. i IN c /\ u IN ring_carrier k /\ v IN ring_carrier k /\
                         hold i u /\ hold i v ==> hold i (ring_add k u v)) /\
                (!i n u. i IN c /\ u IN ring_carrier k /\ hold i u
                         ==> hold i (ring_mul k (ring_of_int k n) u))
                ==> !i. i IN c ==> hold i (y i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC RH_CLOCK_RUN_STRONG_INDUCT THEN
  ASM_SMT_TAC[rh_clock_formula_over; rh_clock_is_split; RH_CLOCK_TAG_COMPARE_RUN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Tag verification of one job inside the spectral algebra.                  *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_SPEED_TRACE_TAG = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj
    (f:(C,rh_clock_letter)rh_clock_expr) gm u y r.
        rh_clock_params p /\
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        gm IN ring_carrier k /\ ~(gm = ring_0 k) /\
        rh_clock_tag_letter_conditions p s A alg spec gm u /\
        y IN ring_carrier A /\
        spec (rh_clock_params_m p) y SUBSET rh_clock_tag_scene_anchor s /\
        rh_clock_is_correction p Cs (rh_clock_tag_scene_time s) f (:B->B) /\
        rh_clock_trace A Cs
          (rh_clock_tag_safe_hold s spec (rh_clock_params_m p)) u y f
          (rh_clock_tag_scene_ends s) r
        ==> spec (rh_clock_params_m p)
              (ring_sub A
                 (ring_mul A (alg (ring_pow k gm (rh_clock_params_d p)))
                    (ring_mul A (u rh_clock_letter_bit) y))
                 r) SUBSET
            (:momentum) DIFF rh_clock_tag_scene_endpoint s /\
            spec (rh_clock_params_m p) r SUBSET
            (:momentum) DIFF rh_clock_tag_scene_rest s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_COMPARE_CUTS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_clock_tag_letter_conditions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_is_correction]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_trace]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:C->B` (X_CHOOSE_THEN `z:C->B` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `r = ring_sum A (rh_clock_tag_scene_ends s) (z:C->B)` THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_COMPARE_SPEED) THEN
  SUBGOAL_THEN `!i. i IN Cs ==> (x:C->B) i IN ring_carrier A` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_is_split]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_letter_bit IN rh_clock_letters (rh_clock_params_big_b p)`
  ASSUME_TAC THENL [REWRITE_TAC[rh_clock_letters; IN_INSERT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `rh_clock_letters (rh_clock_params_big_b p)` o
    MATCH_MP RH_CLOCK_TAG_COMPARE_RUN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `g = ring_mul (A:B ring)
                    ((alg:K->B) (ring_pow (k:K ring) gm (rh_clock_params_d p)))
                    (ring_mul A ((u:rh_clock_letter->B) rh_clock_letter_bit) y)` THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier A` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub A g (ring_sum A (rh_clock_tag_scene_ends s) (z:C->B)) IN
      rh_clock_tag_confined A spec (rh_clock_params_m p)
        ((:momentum) DIFF rh_clock_tag_scene_endpoint s)`
    MP_TAC THENL [ALL_TAC; SIMP_TAC[rh_clock_tag_confined; IN_ELIM_THM]] THEN
    SUBGOAL_THEN
     `ring_sub A g (ring_sum A (rh_clock_tag_scene_ends s) (z:C->B)) =
      ring_sum A Cs (\i. ring_sub A ((proj:C->B->B) i g)
                           (if i IN rh_clock_tag_scene_ends s then z i
                            else ring_0 A))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_CONF_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ABBREV_TAC
       `V = ring_sum (A:B ring) (Cs:C->bool)
              (\j. rh_clock_expr_eval (rh_clock_tag_end (k:K ring) A (alg:K->B)) Cs
                     (\l. rh_clock_tag_end_mat A Cs (proj:C->B->B)
                            ((u:rh_clock_letter->B) l))
                     (f:(C,rh_clock_letter)rh_clock_expr) i j
                     (rh_clock_tag_cuts_cut proj (y:B) j))` THEN
      SUBGOAL_THEN `(V:B) IN ring_carrier A` ASSUME_TAC THENL
       [EXPAND_TAC "V" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub A ((proj:C->B->B) i g) ((z:C->B) i) =
        ring_add A (ring_sub A (rh_clock_tag_cuts_cut proj g i) V)
                   (ring_sub A V (z i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[rh_clock_tag_cuts_cut] THEN CONV_TAC SYM_CONV THEN
        W(MATCH_MP_TAC o RING_RULE o snd) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_CONF_ADD THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "V" THEN EXPAND_TAC "g" THEN
        ASM_SIMP_TAC[RH_CLOCK_TAG_SPEED_CORRECTION];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub A (V:B) ((z:C->B) i) IN
        rh_clock_tag_speed_errors A spec (rh_clock_params_m p) target
          (2 * rh_clock_params_k p)`
      MP_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[rh_clock_tag_speed_errors; rh_clock_tag_confined; IN_ELIM_THM] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
      MP_TAC(ISPECL [`p:rh_clock_params`; `Cs:C->bool`; `s:(C)rh_clock_tag_scene`;
                     `forward:num->momentum->bool`; `target:num->momentum->bool`;
                     `A:B ring`; `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                     `rh_clock_expr_deg (\l:rh_clock_letter. 1)
                        (f:(C,rh_clock_letter)rh_clock_expr)`;
                     `2 * rh_clock_params_k p`] RH_CLOCK_TAG_COMPARE_ERRORS_MONO) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                     `p:rh_clock_params`; `Cs:C->bool`; `s:(C)rh_clock_tag_scene`;
                     `forward:num->momentum->bool`; `target:num->momentum->bool`;
                     `proj:C->B->B`; `u:rh_clock_letter->B`;
                     `rh_clock_letters (rh_clock_params_big_b p)`]
        RH_CLOCK_TAG_COMPARE_RUN_ERROR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`f:(C,rh_clock_letter)rh_clock_expr`; `x:C->B`;
                                 `z:C->B`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`0`; `rh_clock_tag_cuts_cut (proj:C->B->B) y`]) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[rh_clock_tag_cuts_cut; RH_CLOCK_TAG_COMPARE_SPLIT_ERROR];
        DISCH_THEN(MP_TAC o SPEC `i:C`) THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RING_SUB_RZERO] THEN
      REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET; IN_DIFF; IN_UNIV] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN Cs
        ==> rh_clock_tag_safe_hold s spec (rh_clock_params_m p) i ((z:C->B) i)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_CLOCK_TAG_COMPARE_RUN_HELD) THEN
    EXISTS_TAC `rh_clock_letters (rh_clock_params_big_b p)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
    REWRITE_TAC[rh_clock_tag_safe_hold] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_clock_is_split; rh_clock_tag_safe_hold];
      ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_SPEC_ZERO];
      REPEAT STRIP_TAC THEN TRANS_TAC SUBSET_TRANS `(spec:num->B->momentum->bool) (rh_clock_params_m
        p) u' UNION spec (rh_clock_params_m p) v` THEN
      ASM_SIMP_TAC[UNION_SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum A (rh_clock_tag_scene_ends s) (z:C->B) IN
    rh_clock_tag_confined A spec (rh_clock_params_m p)
      ((:momentum) DIFF rh_clock_tag_scene_rest s)`
  MP_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_TAG_COMPARE_CONF_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET; IN_DIFF; IN_UNIV] THEN
    ASM_SMT_TAC[rh_clock_tag_safe_hold];
    SIMP_TAC[rh_clock_tag_confined; IN_ELIM_THM]]);;
