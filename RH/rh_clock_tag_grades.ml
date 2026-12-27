(* ========================================================================= *)
(* Path semantics for the clock potential. The additive and multiplicative   *)
(* path calculus (rh_clock_pot of RH/rh_clock_window_api.ml) is              *)
(* instantiated in the tag test with spectra: a component has a position     *)
(* (cell), a degree (letter steps from the anchor) and a credit (tags        *)
(* passed in the target region); a matrix of grade (d,c) sends such signals  *)
(* to signals of degree increased by d and credit by c, up to degree 2k,     *)
(* block by block.                                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A spectral algebra of level rh_clock_params_m p is the data            *)
(*    (k, A, alg, spec) with rh_spectral_algebra k (rh_clock_params_m p) A   *)
(*    alg spec (RH/rh_activation_transfer_defs.ml): k:K ring, the carrier    *)
(*    ring A:B ring, the algebra map alg, spectra spec. Passing a tag is     *)
(*    rh_spectral_algebra_pass spec. The coordinate s of a momentum Q is     *)
(*    rh_momentum_s Q.                                                       *)
(*  - Scenes, speeds and cuts: RH/rh_clock_tag_speed.ml and                  *)
(*    RH/rh_clock_tag_cuts.ml: the cells are a finite set Cs:C->bool, the    *)
(*    speed data are forward, target with                                    *)
(*    rh_clock_tag_speed p Cs s forward target, and the cuts are             *)
(*    proj:C->B->B with rh_clock_tag_cuts k A alg spec Cs                    *)
(*    (rh_clock_tag_scene_cone s) proj (which includes FINITE Cs). The       *)
(*    vector of the cuts of y is rh_clock_tag_cuts_cut proj y.               *)
(*  - The submodules rh_clock_tag_confined and rh_clock_tag_speed_state are  *)
(*    sets of carrier elements with closure theorems                         *)
(*    (RH_CLOCK_TAG_CONFINED, RH_CLOCK_TAG_SPEED_STATE_CLOSED); the          *)
(*    complement of a set S of momenta is (:momentum) DIFF S.                *)
(*  - The ring of k-linear endomorphisms of A (product the composition) is   *)
(*    the sring rh_clock_tag_end k A alg: its carrier is the module          *)
(*    homomorphisms of algebra_module (k,A) alg that are EXTENSIONAL on the  *)
(*    carrier of A (canonical representatives), its operations are           *)
(*    pointwise (and composition) restricted to the carrier                  *)
(*    (RH_CLOCK_TAG_END). The matrices of endomorphisms on the cells are     *)
(*    rh_clock_matrix (rh_clock_tag_end k A alg) Cs, and a matrix M acting   *)
(*    on a vector v is ring_sum A Cs (\j. M i j (v j)).                      *)
(*  - The matrix of u, as a matrix over the endomorphism sring, is           *)
(*    rh_clock_tag_end_mat A Cs proj u: the matrix                           *)
(*    rh_clock_tag_cuts_mat A proj u of RH/rh_clock_tag_cuts.ml restricted   *)
(*    to cells and to the carrier (RH_CLOCK_TAG_END_MAT gives that it is a   *)
(*    matrix over the sring and its values).                                 *)
(*  - The states and the grades are rh_clock_tag_speed_state and             *)
(*    rh_clock_tag_speed_grade (a function num->num->matrix set); that this  *)
(*    grading is a pot (rh_clock_pot) is the theorem                         *)
(*    RH_CLOCK_TAG_SPEED_POT, so the grade (d,c) of the pot is               *)
(*    rh_clock_tag_speed_grade ... d c.                                      *)
(*  - Masks are rh_clock_mask over the endomorphism sring.                   *)
(* Elements u, y are in the carrier of A; i is a cell in Cs; the entry       *)
(* condition of RH_CLOCK_TAG_SPEED_SLOW_DISCARD is for cells in Cs;          *)
(* RH_CLOCK_TAG_SPEED_POT assumes FINITE Cs. The lemmas                      *)
(* RH_CLOCK_TAG_SPEED_CREDIT_LE_TAU, _BLOCK, _ANCHOR_STATE, _STATE_MEM and   *)
(* _STATE_MONO are internal.                                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_clock_tag_cuts.ml";;
needs "RH/rh_clock_tag_speed.ml";;
needs "RH/rh_clock_window_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Confined elements.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_confined = new_definition
 `rh_clock_tag_confined (A:B ring) (spec:num->B->momentum->bool) (i:num)
                        (S:momentum->bool) =
    {x | x IN ring_carrier A /\ spec i x SUBSET S}`;;

let RH_CLOCK_TAG_CONFINED = prove
 (`!(k:K ring) m (A:B ring) alg spec i S.
        rh_spectral_algebra k m A alg spec
        ==> rh_clock_tag_confined A spec i S SUBSET ring_carrier A /\
            ring_0 A IN rh_clock_tag_confined A spec i S /\
            (!x y. x IN rh_clock_tag_confined A spec i S /\
                   y IN rh_clock_tag_confined A spec i S
                   ==> ring_add A x y IN rh_clock_tag_confined A spec i S) /\
            (!x. x IN rh_clock_tag_confined A spec i S
                 ==> ring_neg A x IN rh_clock_tag_confined A spec i S) /\
            (!x y. x IN rh_clock_tag_confined A spec i S /\
                   y IN rh_clock_tag_confined A spec i S
                   ==> ring_sub A x y IN rh_clock_tag_confined A spec i S) /\
            (!c x. c IN ring_carrier k /\
                   x IN rh_clock_tag_confined A spec i S
                   ==> ring_mul A (alg c) x IN
                       rh_clock_tag_confined A spec i S) /\
            (!(t:J->bool) f.
                FINITE t /\
                (!j. j IN t ==> f j IN rh_clock_tag_confined A spec i S)
                ==> ring_sum A t f IN rh_clock_tag_confined A spec i S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  SUBGOAL_THEN
    `(spec:num->B->momentum->bool) i (ring_0 A) = {}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_SPEC_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET_RESTRICT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_0];
    ASM_REWRITE_TAC[EMPTY_SUBSET];
    ASM_SMT_TAC[RING_ADD];
    ASM_SMT_TAC[RING_NEG; RH_SPECTRAL_ALGEBRA_SPEC_NEG];
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(spec:num->B->momentum->bool) i x UNION spec i y` THEN
      ASM_SIMP_TAC[UNION_SUBSET; RH_SPECTRAL_ALGEBRA_SPEC_SUB]];
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[RING_SUM] THEN GEN_TAC THEN X_GEN_TAC `f:J->B` THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:J->bool`,`t:J->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM_CLAUSES; EMPTY_SUBSET]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:J`; `t:J->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
      RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The ring of k-linear endomorphisms.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_end = new_definition
 `rh_clock_tag_end (k:K ring) (A:B ring) (alg:K->B) =
    sring({f | module_homomorphism k
                 (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
               EXTENSIONAL (ring_carrier A) f},
          RESTRICTION (ring_carrier A) (\x. ring_0 A),
          RESTRICTION (ring_carrier A) (\x. x),
          (\f. RESTRICTION (ring_carrier A) (\x. ring_neg A (f x))),
          (\f g. RESTRICTION (ring_carrier A) (\x. ring_add A (f x) (g x))),
          (\f g. RESTRICTION (ring_carrier A) (\x. f (g x))))`;;

let RH_CLOCK_TAG_EXTENSIONAL_APP = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  ASM_SMT_TAC[IN; IN_EXTENSIONAL]);;

let RH_CLOCK_TAG_END_HOM_PROPS = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) f.
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f
        ==> (!x. x IN ring_carrier A ==> f x IN ring_carrier A) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> f (ring_add A x y) = ring_add A (f x) (f y))`,
  ASM_SIMP_TAC[algebra_module; module_homomorphism; group_homomorphism;
    RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]);;

let RH_CLOCK_TAG_END_HOM_RESTRICT = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) f.
        ring_homomorphism (k,A) alg /\
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (RESTRICTION (ring_carrier A) f)`,
  ASM_SMT_TAC[MODULE_ALGEBRA_MODULE; algebra_module; MODULE_HOMOMORPHISM_EQ;
    RING_ADDITIVE_GROUP; RESTRICTION]);;

let RH_CLOCK_TAG_END_HOM_ZERO = prove
 (`!(k:K ring) (A:B ring) (alg:K->B).
        ring_homomorphism (k,A) alg
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (\x. ring_0 A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `algebra_module (k,A) (alg:K->B)`;
                 `algebra_module (k,A) (alg:K->B)`]
    MODULE_HOMOMORPHISM_ZERO) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE]);;

let RH_CLOCK_TAG_END_HOM_NEG = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) f.
        ring_homomorphism (k,A) alg /\
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (\x. ring_neg A (f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (algebra_module (k,A) alg,algebra_module (k,A) (alg:K->B))
      (\x. ring_neg A x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                   `ring_neg A (ring_1 A):B`]
      MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL) THEN
    ASM_SMT_TAC[RING_NEG; RING_1; MODULE_ALGEBRA_MODULE; algebra_module;
      MODULE_HOMOMORPHISM_EQ; RING_ADDITIVE_GROUP; RING_MUL_LNEG; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; o_DEF]);;

let RH_CLOCK_TAG_END_HOM_ADD = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) f g.
        ring_homomorphism (k,A) alg /\
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) g
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (\x. ring_add A (f x) (g x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[algebra_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_additive_group (A:B ring)`;
                 `\a x. ring_mul A ((alg:K->B) a) x`;
                 `ring_additive_group (A:B ring)`;
                 `\a x. ring_mul A ((alg:K->B) a) x`; `f:B->B`; `g:B->B`]
    MODULE_HOMOMORPHISM_GROUP_MUL) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]);;

let RH_CLOCK_TAG_END_HOM_COMP = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) f g.
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) g
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (\x. f (g x))`,
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; o_DEF]);;

let RH_CLOCK_TAG_END = prove
 (`!(k:K ring) (A:B ring) alg.
        field k /\ ring_homomorphism (k,A) alg
        ==> sring_carrier (rh_clock_tag_end k A alg) =
            {f | module_homomorphism k
                   (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
                 EXTENSIONAL (ring_carrier A) f} /\
            sring_0 (rh_clock_tag_end k A alg) =
            RESTRICTION (ring_carrier A) (\x. ring_0 A) /\
            sring_1 (rh_clock_tag_end k A alg) =
            RESTRICTION (ring_carrier A) (\x. x) /\
            sring_neg (rh_clock_tag_end k A alg) =
            (\f. RESTRICTION (ring_carrier A) (\x. ring_neg A (f x))) /\
            sring_add (rh_clock_tag_end k A alg) =
            (\f g. RESTRICTION (ring_carrier A) (\x. ring_add A (f x) (g x))) /\
            sring_mul (rh_clock_tag_end k A alg) =
            (\f g. RESTRICTION (ring_carrier A) (\x. f (g x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rhs(snd(strip_forall(concl rh_clock_tag_end)))))
   (CONJUNCT2 sring_tybij)))) THEN
  REWRITE_TAC[GSYM rh_clock_tag_end] THEN ANTS_TAC THENL
   [ALL_TAC;
    SIMP_TAC[sring_carrier; sring_0; sring_1; sring_neg; sring_add;
             sring_mul]] THEN
  REPEAT CONJ_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; RH_CLOCK_TAG_EXTENSIONAL_APP] THENL
   [ASM_SMT_TAC[RESTRICTION; RH_CLOCK_TAG_END_HOM_RESTRICT;
     RH_CLOCK_TAG_END_HOM_ZERO];
    ASM_SMT_TAC[RESTRICTION; RH_CLOCK_TAG_END_HOM_RESTRICT;
      MODULE_HOMOMORPHISM_ID];
    ASM_SMT_TAC[RH_CLOCK_TAG_END_HOM_RESTRICT; RH_CLOCK_TAG_END_HOM_NEG;
      RESTRICTION];
    ASM_SIMP_TAC[RH_CLOCK_TAG_END_HOM_RESTRICT; RH_CLOCK_TAG_END_HOM_ADD;
      RESTRICTION];
    ASM_SIMP_TAC[RH_CLOCK_TAG_END_HOM_RESTRICT; RH_CLOCK_TAG_END_HOM_COMP;
      RESTRICTION];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_TAG_END_HOM_PROPS; FUN_EQ_THM; RESTRICTION;
    RING_ADD_LZERO; RING_ADD_LNEG; RING_ADD_ASSOC; RING_ADD_SYM]);;

let rh_clock_tag_end_mat = new_definition
 `rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B) (u:B) =
    RESTRICTION Cs (\i. RESTRICTION Cs (\j.
      RESTRICTION (ring_carrier A) (rh_clock_tag_cuts_mat A proj u i j)))`;;

let RH_CLOCK_TAG_END_MAT = prove
 (`!(k:K ring) (A:B ring) alg spec (Cs:C->bool) cone proj u.
        field k /\ ring_homomorphism (k,A) alg /\
        rh_clock_tag_cuts k A alg spec Cs cone proj /\ u IN ring_carrier A
        ==> rh_clock_tag_end_mat A Cs proj u IN
            rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
            (!i j x. i IN Cs /\ j IN Cs /\ x IN ring_carrier A
                     ==> rh_clock_tag_end_mat A Cs proj u i j x =
                         proj i (ring_mul A u x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_tag_cuts]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_tag_end_mat] THEN
    MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_TAG_END; IN_ELIM_THM;
                 RH_CLOCK_TAG_EXTENSIONAL_APP; RESTRICTION] THEN
    MATCH_MP_TAC RH_CLOCK_TAG_END_HOM_RESTRICT THEN
    ASM_REWRITE_TAC[rh_clock_tag_cuts_mat] THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                   `(proj:C->B->B) i`; `ring_mul A u:B->B`]
      RH_CLOCK_TAG_END_HOM_COMP) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL];
    SIMP_TAC[rh_clock_tag_end_mat; RESTRICTION; RH_CLOCK_TAG_CUTS_MAT_APPLY]]);;

(* ------------------------------------------------------------------------- *)
(* States, grades and the path pot.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_speed_state = new_definition
 `rh_clock_tag_speed_state (A:B ring) (spec:num->B->momentum->bool)
                           (p:rh_clock_params) (s:(C)rh_clock_tag_scene)
                           (forward:num->momentum->bool)
                           (target:num->momentum->bool) (i:C) (n:num)
                           (h:num) =
    rh_clock_tag_confined A spec (rh_clock_params_m p)
      (rh_clock_tag_scene_cone s i INTER forward n) INTER
    rh_clock_tag_confined A spec h ((:momentum) DIFF target n)`;;

let rh_clock_tag_speed_grade = new_definition
 `rh_clock_tag_speed_grade (k:K ring) (A:B ring) (alg:K->B)
                           (spec:num->B->momentum->bool)
                           (p:rh_clock_params) (Cs:C->bool)
                           (s:(C)rh_clock_tag_scene)
                           (forward:num->momentum->bool)
                           (target:num->momentum->bool) (d:num) (c:num) =
    {M | M IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
         !i j n h x.
            i IN Cs /\ j IN Cs /\ n + d <= 2 * rh_clock_params_k p /\
            x IN rh_clock_tag_speed_state A spec p s forward target j n h
            ==> M i j x IN
                rh_clock_tag_speed_state A spec p s forward target i
                  (n + d) (h + c)}`;;

let RH_CLOCK_TAG_SPEED_STATE_MEM = prove
 (`!(A:B ring) spec p (s:(C)rh_clock_tag_scene) forward target i n h x.
        x IN rh_clock_tag_speed_state A spec p s forward target i n h <=>
        x IN ring_carrier A /\
        spec (rh_clock_params_m p) x SUBSET
        rh_clock_tag_scene_cone s i INTER forward n /\
        spec h x SUBSET (:momentum) DIFF target n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_tag_speed_state; rh_clock_tag_confined; IN_INTER;
              IN_ELIM_THM] THEN
  CONV_TAC TAUT);;

let RH_CLOCK_TAG_SPEED_STATE_CLOSED = prove
 (`!(k:K ring) (A:B ring) alg spec p.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec
        ==> !(s:(C)rh_clock_tag_scene) forward target i n h.
              rh_clock_tag_speed_state A spec p s forward target i n h
              SUBSET ring_carrier A /\
              ring_0 A IN
              rh_clock_tag_speed_state A spec p s forward target i n h /\
              (!x y. x IN rh_clock_tag_speed_state A spec p s forward target
                            i n h /\
                     y IN rh_clock_tag_speed_state A spec p s forward target
                            i n h
                     ==> ring_add A x y IN
                         rh_clock_tag_speed_state A spec p s forward target
                           i n h) /\
              (!x. x IN rh_clock_tag_speed_state A spec p s forward target
                          i n h
                   ==> ring_neg A x IN
                       rh_clock_tag_speed_state A spec p s forward target
                         i n h) /\
              (!(t:C->bool) f.
                  FINITE t /\
                  (!j. j IN t
                       ==> f j IN rh_clock_tag_speed_state A spec p s forward
                                    target i n h)
                  ==> ring_sum A t f IN
                      rh_clock_tag_speed_state A spec p s forward target
                        i n h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_tag_speed_state] THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                 `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene) i INTER
                  (forward:num->momentum->bool) n`]
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_CONFINED)) THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `h:num`;
                 `(:momentum) DIFF (target:num->momentum->bool) n`]
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_CONFINED)) THEN
  ASM_SMT_TAC[]);;

let RH_CLOCK_TAG_SPEED_STATE_SUM = prove
 (`!(k:K ring) (A:B ring) alg spec p (s:(C)rh_clock_tag_scene) forward
    target i n h (t:C->bool) f.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        FINITE t /\
        (!l. l IN t
             ==> f l IN
                 rh_clock_tag_speed_state A spec p s forward target i n h)
        ==> ring_sum A t f IN
            rh_clock_tag_speed_state A spec p s forward target i n h`,
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_STATE_CLOSED]);;

let RH_CLOCK_TAG_SPEED_STATE_MONO = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target i n n'
    h h'.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\ n <= n' /\ h' <= h
        ==> rh_clock_tag_speed_state A spec p s forward target i n h SUBSET
            rh_clock_tag_speed_state A spec p s forward target i n' h'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_tag_speed]) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[RH_CLOCK_TAG_SPEED_STATE_MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    TRANS_TAC SUBSET_TRANS `(spec:num->B->momentum->bool) h x` THEN
    ASM_SMT_TAC[]]);;

let RH_CLOCK_TAG_SPEED_GRADE_MEM = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target d c M.
        M IN rh_clock_tag_speed_grade k A alg spec p Cs s forward target d c <=>
        M IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
        !i j n h x.
           i IN Cs /\ j IN Cs /\ n + d <= 2 * rh_clock_params_k p /\
           x IN rh_clock_tag_speed_state A spec p s forward target j n h
           ==> M i j x IN
               rh_clock_tag_speed_state A spec p s forward target i
                 (n + d) (h + c)`,
  REWRITE_TAC[rh_clock_tag_speed_grade; IN_ELIM_THM]);;

let RH_CLOCK_TAG_END_SUM_APPLY = prove
 (`!(k:K ring) (A:B ring) alg.
        field k /\ ring_homomorphism (k,A) alg
        ==> !(t:C->bool).
              FINITE t
              ==> !f x. (!l. l IN t
                             ==> f l IN
                                 sring_carrier (rh_clock_tag_end k A alg)) /\
                        x IN ring_carrier A
                        ==> sring_sum (rh_clock_tag_end k A alg) t f x =
                            ring_sum A t (\l. f l x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_END) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SRING_SUM_CLAUSES; RING_SUM_CLAUSES; RESTRICTION];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `t:C->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:C->B->B) a x IN ring_carrier A` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:C->B->B) a IN
      sring_carrier (rh_clock_tag_end (k:K ring) (A:B ring) (alg:K->B))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_CLOCK_TAG_END_HOM_PROPS o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; RING_SUM_CLAUSES; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The two facts of a spectral algebra that every proof below starts from.   *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_FIELD_HOM = prove
 (`!(k:K ring) m (A:B ring) alg spec.
        rh_spectral_algebra k m A alg spec
        ==> field k /\ ring_homomorphism (k,A) alg`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]);;

let RH_CLOCK_TAG_SPEED_POT = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        FINITE Cs /\ rh_clock_tag_speed p Cs s forward target
        ==> rh_clock_pot (rh_clock_tag_end k A alg) Cs
              (rh_clock_tag_speed_grade k A alg spec p Cs s forward target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_SPEED_STATE_CLOSED) THEN
  REWRITE_TAC[rh_clock_pot] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[SUBSET; RH_CLOCK_TAG_SPEED_GRADE_MEM];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REWRITE_TAC[RH_CLOCK_TAG_SPEED_GRADE_MEM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM]) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY; RH_CLOCK_TAG_END; RESTRICTION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; RH_CLOCK_TAG_SPEED_GRADE_MEM] THEN
    X_GEN_TAC `M:C->C->B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:C`; `j:C`; `n:num`; `h0:num`; `x:B`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
    ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_STATE_MONO];
    REWRITE_TAC[RH_CLOCK_TAG_SPEED_GRADE_MEM; RH_CLOCK_MATRIX_OPS_IN;
                ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM]) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RH_CLOCK_TAG_END; RESTRICTION];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RH_CLOCK_TAG_SPEED_GRADE_MEM; RH_CLOCK_MATRIX_OPS_IN] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!a b. a IN Cs /\ b IN Cs
            ==> (x:C->C->B->B) a b IN
                sring_carrier (rh_clock_tag_end (k:K ring) A alg) /\
                (y:C->C->B->B) a b IN
                sring_carrier (rh_clock_tag_end k A alg)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_MATRIX_IN];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:C`; `j:C`; `n:num`; `h0:num`; `z:B`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM]) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
    MP_TAC(SPEC_ALL RH_CLOCK_TAG_END_SUM_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Cs:C->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\l. sring_mul (rh_clock_tag_end (k:K ring) A alg)
             ((x:C->C->B->B) i l) ((y:C->C->B->B) l j)`; `z:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SRING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_STATE_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C->C->B->B) l j z IN ring_carrier A /\
                  y l j z IN
                  rh_clock_tag_speed_state A spec p s forward target l
                    (n + e) (h0 + g)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_STATE_MEM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_CLOCK_TAG_END; RESTRICTION] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[RH_CLOCK_TAG_SPEED_GRADE_MEM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_MASK] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM]) THEN
    ASM_SIMP_TAC[RH_CLOCK_MASK_APPLY] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RH_CLOCK_TAG_END; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Grades of letters and of their masked parts.                              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_SPEED_CREDIT_LE_TAU = prove
 (`!(k:K ring) m (A:B ring) alg spec i x P.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A /\
        P IN spec m x /\ rh_spectral_algebra_pass spec i x P
        ==> i <= rh_spectral_algebra_tau spec m x P`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_PASS_LE_TAU; RH_SPECTRAL_ALGEBRA_PASS_OF_LE;
    rh_spectral_algebra_pass]);;

let RH_CLOCK_TAG_SPEED_BLOCK = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u
    i j n h c x.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        i IN Cs /\ j IN Cs /\ n < 2 * rh_clock_params_k p /\
        x IN rh_clock_tag_speed_state A spec p s forward target j n h /\
        (!Q P R. rh_momentum_sums_to Q P R /\
                 Q IN spec (rh_clock_params_m p) u /\
                 P IN forward n /\ R IN target (n + 1) /\
                 P IN rh_clock_tag_scene_cone s j /\
                 R IN rh_clock_tag_scene_cone s i
                 ==> c = 0 \/
                     ~(Q = rh_momentum_zero) /\
                     rh_spectral_algebra_pass spec c u Q)
        ==> proj i (ring_mul A u x) IN
            rh_clock_tag_speed_state A spec p s forward target i (n + 1)
              (h + c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["sa";"speed0";"cuts0";"uc";"hu";"iC";"jC";"nk";"xs";"gain"]
         (CONJUNCTS th))) THEN
  USE_THEN "speed0" (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["valid";"fmono";"tanti";"anchor";"endpt";"step";"speed";"gap";
          "safe";"ends";"rest"]
         (CONJUNCTS(GEN_REWRITE_RULE I [rh_clock_tag_speed] th)))) THEN
  USE_THEN "cuts0" (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["cfin";"chom";"csum";"cspec"]
         (CONJUNCTS(GEN_REWRITE_RULE I [rh_clock_tag_cuts] th)))) THEN
  REMOVE_THEN "xs" (MP_TAC o GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM])
    THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc")
    (CONJUNCTS_THEN2 (LABEL_TAC "xm") (LABEL_TAC "xh"))) THEN
  REMOVE_THEN "hu" (LABEL_TAC "hu" o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN `ring_mul A u (x:B) IN ring_carrier A` (LABEL_TAC "uxc") THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RH_CLOCK_TAG_SPEED_STATE_MEM; SUBSET; IN_INTER; IN_DIFF;
              IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_END_HOM_PROPS];
    X_GEN_TAC `R:momentum` THEN DISCH_TAC THEN
    REMOVE_THEN "cspec" (MP_TAC o SPECL
     [`i:C`; `rh_clock_params_m p`; `ring_mul A u (x:B)`]) THEN
    ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_SPEC_MUL];
    X_GEN_TAC `R:momentum` THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "cspec" (MP_TAC o SPECL
     [`i:C`; `h + c:num`; `ring_mul A u (x:B)`]) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC `R:momentum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `rh_spectral_algebra_pass spec (h + c) (ring_mul A u (x:B)) R`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[rh_spectral_algebra_pass]] THEN
    MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_MUL_OF_FORALL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_clock_params_m p`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`Q:momentum`; `P:momentum`] THEN STRIP_TAC THEN
    REMOVE_THEN "xm" (MP_TAC o SPEC `P:momentum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `h <= rh_spectral_algebra_tau spec (rh_clock_params_m p) (x:B) P`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_CREDIT_LE_TAU; rh_spectral_algebra_pass];
      ALL_TAC] THEN
    REMOVE_THEN "gain" (MP_TAC o SPECL
     [`Q:momentum`; `P:momentum`; `R:momentum`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `c <= rh_spectral_algebra_tau spec (rh_clock_params_m p) (u:B) Q`
      MP_TAC THENL
       [ASM_SIMP_TAC[RH_CLOCK_TAG_SPEED_CREDIT_LE_TAU];
        ASM_ARITH_TAC]]]);;

let RH_CLOCK_TAG_SPEED_SPEED = prove
 (`!p (Cs:C->bool) s forward target n i j P Q R.
        rh_clock_tag_speed p Cs s forward target /\
        n < 2 * rh_clock_params_k p /\ i IN Cs /\ j IN Cs /\
        rh_momentum_sums_to Q P R /\ Q IN rh_clock_tag_scene_letter s /\
        P IN forward n /\ R IN target (n + 1) /\
        P IN rh_clock_tag_scene_cone s j /\ R IN rh_clock_tag_scene_cone s i
        ==> (lib_ereal_le (rh_momentum_s Q)
                          (lib_ereal (rh_clock_params_a p / &4))
             ==> rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j <
                 rh_clock_params_a p) /\
            (lib_ereal_le (lib_ereal (&4 * rh_clock_params_b p))
                          (rh_momentum_s Q)
             ==> rh_clock_params_b p <=
                 rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j)`,
  REWRITE_TAC[rh_clock_tag_speed] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The grade (1,c) of a letter matrix, from the block estimate.              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_SPEED_GRADE_BLOCK = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u c.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        (c = 0 \/
         !Q. Q IN spec (rh_clock_params_m p) u
             ==> ~(Q = rh_momentum_zero) /\
                 rh_spectral_algebra_pass spec c u Q)
        ==> rh_clock_tag_end_mat A Cs proj u IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1 c`,
  ASM_SMT_TAC[RH_CLOCK_TAG_FIELD_HOM; RH_CLOCK_TAG_END_MAT;
    RH_CLOCK_TAG_SPEED_GRADE_MEM; RH_CLOCK_TAG_SPEED_STATE_MEM;
    RH_CLOCK_TAG_SPEED_BLOCK]);;

let RH_CLOCK_TAG_SPEED_GRADE_LETTER = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s
        ==> rh_clock_tag_end_mat A Cs proj u IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1 0`,
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_GRADE_BLOCK]);;

let RH_CLOCK_TAG_SPEED_GRADE_MID = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        (!Q. Q IN spec (rh_clock_params_m p) u
             ==> ~(Q = rh_momentum_zero) /\
                 rh_spectral_algebra_pass spec 1 u Q)
        ==> rh_clock_tag_end_mat A Cs proj u IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1 1`,
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_GRADE_BLOCK]);;

(* ------------------------------------------------------------------------- *)
(* A masked letter matrix has grade (1,m) as soon as no transition of the    *)
(* letter passes through an entry that the mask keeps.                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_SPEED_GRADE_MASK = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u keep.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        (!i j n Q P R.
             i IN Cs /\ j IN Cs /\ n < 2 * rh_clock_params_k p /\
             rh_momentum_sums_to Q P R /\
             Q IN spec (rh_clock_params_m p) u /\
             P IN forward n /\ R IN target (n + 1) /\
             P IN rh_clock_tag_scene_cone s j /\
             R IN rh_clock_tag_scene_cone s i
             ==> ~keep i j)
        ==> rh_clock_mask (rh_clock_tag_end k A alg) Cs keep
              (rh_clock_tag_end_mat A Cs proj u) IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1
              (rh_clock_params_m p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_SPEED_STATE_CLOSED) THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `Cs:C->bool`;
                 `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene)`;
                 `proj:C->B->B`; `u:B`] RH_CLOCK_TAG_END_MAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[RH_CLOCK_TAG_SPEED_GRADE_MEM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_MASK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM]) THEN
  ASM_SIMP_TAC[RH_CLOCK_MASK_APPLY] THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_BLOCK];
    ASM_SIMP_TAC[RH_CLOCK_TAG_END; RESTRICTION]]);;

let RH_CLOCK_TAG_SPEED_GRADE_LO = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        (!Q. Q IN spec (rh_clock_params_m p) u
             ==> lib_ereal_le (rh_momentum_s Q)
                              (lib_ereal (rh_clock_params_a p / &4)))
        ==> rh_clock_mask (rh_clock_tag_end k A alg) Cs
              (\i j. rh_clock_params_a p <=
                     rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j)
              (rh_clock_tag_end_mat A Cs proj u) IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1
              (rh_clock_params_m p)`,
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_GRADE_MASK; RH_CLOCK_TAG_SPEED_SPEED]);;

let RH_CLOCK_TAG_SPEED_GRADE_HI = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj u.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        u IN ring_carrier A /\
        spec (rh_clock_params_m p) u SUBSET rh_clock_tag_scene_letter s /\
        (!Q. Q IN spec (rh_clock_params_m p) u
             ==> lib_ereal_le (lib_ereal (&4 * rh_clock_params_b p))
                              (rh_momentum_s Q))
        ==> rh_clock_mask (rh_clock_tag_end k A alg) Cs
              (\i j. rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j <
                     rh_clock_params_b p)
              (rh_clock_tag_end_mat A Cs proj u) IN
            rh_clock_tag_speed_grade k A alg spec p Cs s forward target 1
              (rh_clock_params_m p)`,
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_GRADE_MASK; RH_CLOCK_TAG_SPEED_SPEED]);;

(* ------------------------------------------------------------------------- *)
(* Discarding full-credit and slow matrices.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_SPEED_ANCHOR_STATE = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj y j.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        y IN ring_carrier A /\
        spec (rh_clock_params_m p) y SUBSET rh_clock_tag_scene_anchor s /\
        j IN Cs
        ==> proj j y IN
            rh_clock_tag_speed_state A spec p s forward target j 0 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_tag_cuts]) THEN
  ASM_REWRITE_TAC[RH_CLOCK_TAG_SPEED_STATE_MEM] THEN
  ASM_SMT_TAC[rh_clock_tag_speed; RH_SPECTRAL_ALGEBRA_AXIOMS;
    RH_CLOCK_TAG_END_HOM_PROPS]);;

let RH_CLOCK_TAG_SPEED_FULL_DISCARD = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj y
    M i.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        y IN ring_carrier A /\
        spec (rh_clock_params_m p) y SUBSET rh_clock_tag_scene_anchor s /\
        M IN rh_clock_tag_speed_grade k A alg spec p Cs s forward target
               (2 * rh_clock_params_k p) (rh_clock_params_m p) /\
        i IN Cs
        ==> ring_sum A Cs (\j. M i j (rh_clock_tag_cuts_cut proj y j)) IN
            rh_clock_tag_confined A spec (rh_clock_params_m p)
              ((:momentum) DIFF rh_clock_tag_scene_endpoint s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_tag_cuts_cut] THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                 `(:momentum) DIFF
                  rh_clock_tag_scene_endpoint (s:(C)rh_clock_tag_scene)`]
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_CONFINED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_tag_cuts]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_GRADE_MEM]) THEN
  DISCH_THEN(MP_TAC o SPECL [`i:C`; `j:C`; `0`; `0`; `(proj:C->B->B) j y`] o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; LE_REFL; RH_CLOCK_TAG_SPEED_STATE_MEM;
    rh_clock_tag_confined; IN_ELIM_THM; RH_CLOCK_TAG_SPEED_ANCHOR_STATE] THEN
  ASM_SMT_TAC[rh_clock_tag_speed]);;

let RH_CLOCK_TAG_SPEED_SLOW_DISCARD = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj y
    M i.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        y IN ring_carrier A /\
        spec (rh_clock_params_m p) y SUBSET rh_clock_tag_scene_anchor s /\
        M IN rh_clock_tag_speed_grade k A alg spec p Cs s forward target
               (2 * rh_clock_params_k p) 0 /\
        (!i j. i IN Cs /\ j IN Cs /\
               ~(M i j = sring_0 (rh_clock_tag_end k A alg))
               ==> rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j <
                   &2 * &(rh_clock_params_k p) * rh_clock_params_a p) /\
        i IN Cs
        ==> ring_sum A Cs (\j. M i j (rh_clock_tag_cuts_cut proj y j)) IN
            rh_clock_tag_confined A spec (rh_clock_params_m p)
              ((:momentum) DIFF rh_clock_tag_scene_endpoint s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["sa";"speed0";"cuts0";"yc";"hy";"hm";"hslow";"iC"]
         (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  REWRITE_TAC[rh_clock_tag_cuts_cut] THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                 `(:momentum) DIFF
                  rh_clock_tag_scene_endpoint (s:(C)rh_clock_tag_scene)`]
    (INST_TYPE [`:C`,`:J`] RH_CLOCK_TAG_CONFINED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "conf") THEN
  USE_THEN "conf" (MATCH_MP_TAC o last o CONJUNCTS) THEN
  CONJ_TAC THENL
   [USE_THEN "cuts0" (MP_TAC o GEN_REWRITE_RULE I [rh_clock_tag_cuts]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_SPEED_ANCHOR_STATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "y0") THEN
  USE_THEN "y0" (MP_TAC o GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_STATE_MEM])
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc")
    (CONJUNCTS_THEN2 (LABEL_TAC "pm") (K ALL_TAC))) THEN
  ASM_CASES_TAC
   `(M:C->C->B->B) i j = sring_0 (rh_clock_tag_end (k:K ring) A alg)` THENL
   [ASM_SIMP_TAC[RH_CLOCK_TAG_END; RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "hm" (MP_TAC o SPECL [`i:C`; `j:C`; `0`; `0`; `(proj:C->B->B) j y`] o
    CONJUNCT2 o GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_GRADE_MEM]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL; RH_CLOCK_TAG_SPEED_STATE_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mc")
    (CONJUNCTS_THEN2 (LABEL_TAC "mm") (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[rh_clock_tag_confined; IN_ELIM_THM; SUBSET; IN_DIFF;
    IN_UNIV] THEN
  X_GEN_TAC `R:momentum` THEN REPEAT DISCH_TAC THEN
  USE_THEN "hm" (MP_TAC o SPECL
   [`i:C`; `j:C`; `0`; `rh_clock_params_m p`; `(proj:C->B->B) j y`] o
    CONJUNCT2 o GEN_REWRITE_RULE I [RH_CLOCK_TAG_SPEED_GRADE_MEM]) THEN
  ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_STATE_MEM; rh_clock_tag_speed;
    rh_clock_tag_cuts]);;
