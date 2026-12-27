(* ========================================================================= *)
(* SECTOR TAPS REALIZE THEIR SEMANTICS, INCLUDING EXACT TAPS                 *)
(* (BEAL_PC_WORLD_SEES_TAP_MOD): along an ultrafilter that is not closed     *)
(* under countable intersections the reading                                 *)
(* beal_pc_read_tap_mod L k A c d m f is seen at x iff x is assigned and     *)
(* the value f o x has the supply predicate beal_pc_world_has_tap_mod; an    *)
(* exact tap is approximated in cost by residue taps of large fixed moduli,  *)
(* uniformly in the series (BEAL_PC_READ_TAP_MOD_UB); order and comap of     *)
(* sector taps.                                                              *)
(*                                                                           *)
(*   BEAL_PC_WORLD_DECODE                decoding in a shadowed setting      *)
(*   BEAL_PC_READ_MASK_UB_ANY            a finite set of integers decides    *)
(*                                       all masked additive images          *)
(*   BEAL_PC_READ_TAP_MOD_UB             a large fixed modulus suffices      *)
(*   BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT  exact sector taps supply masked     *)
(*                                       taps on every finite additive image *)
(*   BEAL_PC_WORLD_SEES_TAP_MOD          the semantics                       *)
(*   BEAL_PC_READ_TAP_MOD_MONO, _DVD, _LE_TAP, _NONPOS                       *)
(*                                       the order of sector taps            *)
(*   BEAL_PC_READ_COMAP_TAP_MOD          their comap                         *)
(*                                                                           *)
(* Encoding (as Beal/beal_sector_tap_basic.ml).                              *)
(* - The field is a number field, number_field k; BEAL_PC_WORLD_DECODE       *)
(*   needs field k only. A is one environment with finite nonempty carrier,  *)
(*   the readings are on \i. A; f:idx->K is an integer of k on the carrier;  *)
(*   that f is typed on the sector I of c is                                 *)
(*   beal_cone_env_typed A (beal_cut_i c) f.                                 *)
(* - That the ultrafilter is not closed under countable intersections is     *)
(*   the hypothesis ~beal_countable_inter_filter (FST L). It is in five      *)
(*   theorems (BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT,                           *)
(*   BEAL_PC_WORLD_SEES_TAP_MOD, BEAL_PC_READ_TAP_MOD_MONO, _DVD,            *)
(*   BEAL_PC_READ_COMAP_TAP_MOD) and not in                                  *)
(*   BEAL_PC_READ_TAP_MOD_UB, _LE_TAP, _NONPOS.                              *)
(* - The order of readings is beal_pc_read_le R S; an equation between       *)
(*   readings is an equality (beal_pc_read_tap_mod, beal_pc_read_comap,      *)
(*   beal_pc_read_bot are normalized); an upper bound with the constant      *)
(*   error e is beal_pc_read_ub .. (\i. e).                                  *)
(* - Additive maps ph i, ps i into families G, H of finite abelian groups,   *)
(*   as in the last condition of beal_pc_world_has_tap_mod                   *)
(*   (Beal/beal_sector_tap_definitions.ml). That ph i is injective on a set  *)
(*   s is written out on the elements of s; for the set of the values of     *)
(*   y i, on the values y i w.                                               *)
(* - For all large m is eventually (\m. ..) sequentially.                    *)
(* - UNIFORMITY IN THE SERIES (BEAL_PC_READ_MASK_UB_ANY,                     *)
(*   BEAL_PC_READ_TAP_MOD_UB). The statements quantify over all series L of  *)
(*   the type beal_series, with the type variables A (fields of the          *)
(*   laboratories) and I (index type) of the theorem, INSIDE the existence   *)
(*   of the finite set s and the statement for all large m. HOL cannot       *)
(*   quantify over types inside a formula, so s and the threshold for m may  *)
(*   depend on these two TYPES (not on the series). Nothing is lost: a       *)
(*   proof uses finitely many type instances, and finitely many statements   *)
(*   for all large m hold together for all large m. The only use             *)
(*   (BEAL_WP_TAP_LIMIT of Beal/beal_window_price_reduce.ml) is at one type. *)
(* - BEAL_PC_READ_MASK_UB_ANY: the finite set s is a set of integers of k    *)
(*   (s SUBSET ring_carrier (ring_of_integers k)).                           *)
(* - BEAL_PC_WORLD_DECODE: the typings of x and y (values in the integers    *)
(*   of k) are both hypotheses (the supply of x - y does not type x and y).  *)
(* - BEAL_PC_READ_COMAP_TAP_MOD: the typing of g on the carriers is written  *)
(*   out (it also follows from beal_cone_env_local B A g).                   *)
(* Inputs: Beal/beal_sector_tap_basic.ml (and through it the definitions,    *)
(* the residue ring on codes and the probe laws),                            *)
(* Beal/beal_sector_tap_casting.ml (BEAL_STAP_EXISTS_CAST,                   *)
(* BEAL_STAP_FEE_TENDSTO; through it BEAL_STAP_EXTENSION_UB_OF_LE of         *)
(* Beal/beal_sector_tap_extension.ml, BEAL_STAP_EXISTS_BOUND and             *)
(* BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O of Beal/beal_sector_tap_box.ml).        *)
(* Proofs. BEAL_PC_WORLD_DECODE: BEAL_PC_WORLD_HAS_SUB with                  *)
(* GROUP_HOMOMORPHISM_DIV, BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT,             *)
(* BEAL_PC_WORLD_AT_OF_MASK, BEAL_PC_WORLD_AT_OF_FACTORS,                    *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT and _ADD_EQ. BEAL_PC_READ_MASK_UB_ANY:    *)
(* an integral basis                                                         *)
(* (RING_OF_INTEGERS_FREE), BEAL_STAP_EXISTS_BOUND, BEAL_STAP_FEE_TENDSTO,   *)
(* BEAL_STAP_EXISTS_CAST with the index set (:1),                            *)
(* BEAL_STAP_EXTENSION_UB_OF_LE, BEAL_PC_WORLD_DECODE,                       *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT, BEAL_STAP_BASIC_ASSIGNS_POST (the   *)
(* typing of the box value), with s the set of the values of the box         *)
(* variable, which does not depend on the series.                            *)
(* BEAL_PC_READ_TAP_MOD_UB: from BEAL_PC_READ_MASK_UB_ANY with               *)
(* BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O.                                        *)
(* BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT: BEAL_PC_READ_LE_IFF_UB_ZERO,          *)
(* BEAL_PC_READ_UB_OF_APPROX, BEAL_STAP_SEQ_TENDSTO.                         *)
(* BEAL_PC_WORLD_SEES_TAP_MOD: from BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT and   *)
(* the statements of Beal/beal_sector_tap_basic.ml. The theorems on the      *)
(* order and the comap: from BEAL_PC_WORLD_SEES_TAP_MOD (the                 *)
(* two without the hypothesis on the ultrafilter: from                       *)
(* BEAL_PC_WORLD_SEES_TAP_MOD_OF), Beal/beal_sector_tap_basic.ml and the     *)
(* probe laws.                                                               *)
(* Lemmas:                                                                   *)
(* BEAL_STAP_EXACT_SEES_MASK_READ (the reading of a masked additive image    *)
(* of f is a reading, and what it sees), BEAL_STAP_EXACT_INJ_MOD             *)
(* (injectivity of the coded residue map on a set of integers from that of   *)
(* the residue map).                                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
needs "Beal/beal_sector_tap_casting.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Decoding in a shadowed setting.                                           *)
(* ------------------------------------------------------------------------- *)

(* x is the signal, y the box variable *)
let BEAL_PC_WORLD_DECODE = prove
 (`!(L:beal_series) (k:K ring) W c d x y (G:I->(idx)group) ph.
        beal_pc_series L /\ field k /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. y i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_tap_mod L k W c d 0
          (\i w. ring_sub k (x i w) (y i w)) /\
        beal_pc_world_typed L W (beal_cut_j c) y /\
        beal_pc_world_at L W (vec 0) y /\
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i)) /\
        eventually
         (\i. !w v. ph i (y i w) = ph i (y i v) ==> y i w = y i v) (FST L) /\
        beal_pc_world_has W
          (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                              (vec 0) (beal_cone_up d))
          (\i w. ph i (x i w))
        ==> beal_pc_world_has_tap_mod L k W c d 0 x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
  SUBGOAL_THEN
   `beal_pc_world_has W
      (beal_pc_probe_mask (L:beal_series) (beal_cut_i c) G (beal_cut_j c)
                          (vec 0) (beal_cone_up d))
      (\(i:I) (w:beal_pc_samples). (ph:I->K->idx) i (y i w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `beal_cut_i c`; `G:I->(idx)group`;
      `beal_pc_probe_mask (L:beal_series) (beal_cut_i c) G (beal_cut_j c)
                          (vec 0) (beal_cone_up d)`;
      `\(i:I) (w:beal_pc_samples). (ph:I->K->idx) i (x i w)`;
      `\(i:I) (w:beal_pc_samples).
          (ph:I->K->idx) i (ring_sub k (x i w) (y i w))`]
     BEAL_PC_WORLD_HAS_SUB) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_MASK] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[beal_pc_val_sub; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(x:I->beal_pc_samples->K) i w`;
      `ring_sub (k:K ring) ((x:I->beal_pc_samples->K) i w) (y i w)`] o
     MATCH_MP GROUP_HOMOMORPHISM_DIV o SPEC `i:I`) THEN
    ASM_SIMP_TAC[group_div; RING_ADDITIVE_GROUP; RING_OF_INTEGERS;
      GSYM ring_sub; BEAL_STAP_BASIC_IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r a u:A. a IN ring_carrier r /\ u IN ring_carrier r
                ==> ring_sub r a (ring_sub r a u) = u`) THEN
    ASM_SIMP_TAC[BEAL_RESIDUE_IN_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`\(i:I) (w:beal_pc_samples). ring_sub (k:K ring) (x i w) (y i w)`;
    `y:I->beal_pc_samples->K`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT; BEAL_CONE_TEMP_UP;
      BEAL_PC_WORLD_TYPED_MONO; BEAL_CUT_LE;
        BEAL_PC_WORLD_AT_OF_FACTORS; BEAL_PC_WORLD_AT_OF_MASK;
        BEAL_PC_WORLD_TYPED_MAP];
    REPEAT GEN_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r a u:A. a IN ring_carrier r /\ u IN ring_carrier r
                ==> ring_add r (ring_sub r a u) u = a`) THEN
    ASM_SIMP_TAC[BEAL_RESIDUE_IN_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* A finite set of integers decides all masked additive images.              *)
(* ------------------------------------------------------------------------- *)

(* The reading of a masked additive image of f, and what it sees             *)
(* (BEAL_PC_WORLD_SEES_READ with BEAL_CONE_ENV_TYPED_POST)                   *)
let BEAL_STAP_EXACT_SEES_MASK_READ = prove
 (`!(L:beal_series) (k:K ring) A c d (G:I->(idx)group) ph f.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i))
        ==> beal_pc_read L (\i. A)
              (beal_pc_probe_read L (beal_cut_i c) G (\i. A)
                 (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                                     (vec 0) (beal_cone_up d))
                 (\i x. ph i (f x))) /\
            (!W z. beal_pc_val (\i. beal_cone_env_carrier A) z
                   ==> (beal_pc_world_sees W
                          (beal_pc_probe_read L (beal_cut_i c) G (\i. A)
                             (beal_pc_probe_mask L (beal_cut_i c) G
                                (beal_cut_j c) (vec 0) (beal_cone_up d))
                             (\i x. ph i (f x))) z <=>
                        beal_pc_world_assigns L W (\i. A) z /\
                        beal_pc_world_has W
                          (beal_pc_probe_mask L (beal_cut_i c) G
                             (beal_cut_j c) (vec 0) (beal_cone_up d))
                          (\i w. ph i (f (z i w)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(i:I) (y:idx). y IN beal_cone_env_carrier A
                    ==> (ph:I->K->idx) i (f y) IN group_carrier (G i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_STAP_BASIC_HOM_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_MASK; BEAL_PC_PROBE_READ; beal_pc_envs;
    BEAL_PC_WORLD_SEES_READ; ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_POST]);;

(* Uniformly in the series *)
let BEAL_PC_READ_MASK_UB_ANY = prove
 (`!(k:K ring) A c f (d:real) (e:real).
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        &0 < e
        ==> ?s. FINITE s /\ s SUBSET ring_carrier (ring_of_integers k) /\
                !(L:beal_series) (G:I->(idx)group) ph (H:I->(idx)group) ps.
                    beal_pc_series L /\
                    beal_pc_groups G /\
                    (!i. group_homomorphism
                           (ring_additive_group (ring_of_integers k),G i)
                           (ph i)) /\
                    eventually
                     (\i. !a b. a IN s /\ b IN s /\ ph i a = ph i b
                                ==> a = b) (FST L) /\
                    beal_pc_groups H /\
                    (!i. group_homomorphism
                           (ring_additive_group (ring_of_integers k),H i)
                           (ps i))
                    ==> beal_pc_read_ub L (\i. A)
                          (beal_pc_probe_read L (beal_cut_i c) H (\i. A)
                             (beal_pc_probe_mask L (beal_cut_i c) H
                                (beal_cut_j c) (vec 0) (beal_cone_up d))
                             (\i x. ps i (f x)))
                          (beal_pc_probe_read L (beal_cut_i c) G (\i. A)
                             (beal_pc_probe_mask L (beal_cut_i c) G
                                (beal_cut_j c) (vec 0) (beal_cone_up d))
                             (\i x. ph i (f x)))
                          (\i. e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->K` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  MP_TAC(ISPECL
   [`k:K ring`; `n:num`; `b:num->K`; `beal_cone_env_carrier A`; `f:idx->K`]
   BEAL_STAP_EXISTS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `D = beal_cone_sector_hi (beal_cut_i c) -
        beal_cone_sector_lo (beal_cut_i c)` THEN
  ABBREV_TAC `N = &(CARD((:1) CROSS {q:num | q < n}))` THEN
  MP_TAC(SPECL [`N:real`; `max d (&0)`; `D:real`; `R:real`]
    BEAL_STAP_FEE_TENDSTO) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `l0:real`) THEN
  ABBREV_TAC `l = max l0 (&0)` THEN
  SUBGOAL_THEN
   `&0 <= l /\ &2 * beal_stap_fee N (max d (&0)) D R l <= e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `bx = beal_stap_box (:1) {q:num | q < n} (\j:1. R + l + l)` THEN
  EXISTS_TAC
   `IMAGE (\y:idx. beal_stap_box_val (k:K ring) (:1) n b y one) bx` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; BEAL_STAP_BOX_FINITE; FINITE_1;
     FINITE_NUMSEG_LT];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; BEAL_STAP_BOX_VAL; IN_UNIV];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN INTRO_TAC "sL gG hph inj gH hps" THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:beal_env`; `c:beal_cut`; `(:1)`;
    `n:num`; `b:num->K`; `max d (&0)`; `D:real`; `R:real`; `l:real`;
    `\j:1. (R:real)`; `\(x:idx) (j:1). (f:idx->K) x`]
   BEAL_STAP_EXISTS_CAST) THEN
  ASM_REWRITE_TAC[FINITE_1; IN_UNIV; REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`A:beal_env`; `beal_cut_i c`; `f:idx->K`;
      `\v:K. RESTRICTION (:1) (\j:1. v)`] BEAL_CONE_ENV_TYPED_POST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:beal_env` (X_CHOOSE_THEN `ee:beal_probe`
   (X_CHOOSE_THEN `proj:idx->idx` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `AB = beal_cone_env_prod B (beal_cone_env_atom (beal_cut_j c) bx)` THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC `\i:I. &2 * beal_stap_fee N (max d (&0)) D R l` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_pc_series; BEAL_ASYM_CONST_LE]] THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EXACT_SEES_MASK_READ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seesG")) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:beal_env`;
    `c:beal_cut`; `d:real`; `H:I->(idx)group`; `ps:I->K->idx`; `f:idx->K`]
   BEAL_STAP_EXACT_SEES_MASK_READ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seesH")) THEN
  MATCH_MP_TAC BEAL_STAP_EXTENSION_UB_OF_LE THEN
  MAP_EVERY EXISTS_TAC [`AB:beal_env`; `proj:idx->idx`; `ee:beal_probe`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(i:I) (w:beal_pc_samples).
        proj ((z:beal_val) i w) IN beal_cone_env_carrier A /\
        ixsnd (z i w) IN bx`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_EXTENSION_MAP; beal_pc_val; BEAL_CONE_ENV_PROD;
     BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. beal_cone_env_carrier A)
                (\i w. proj ((z:beal_val) i w))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_val]; ALL_TAC] THEN
  REMOVE_THEN "seesH" (MP_TAC o SPECL
   [`W:beal_pc_world`;
    `\(i:I) (w:beal_pc_samples). (proj:idx->idx) ((z:beal_val) i w)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "seesG" (MP_TAC o SPECL
   [`W:beal_pc_world`;
    `\(i:I) (w:beal_pc_samples). (proj:idx->idx) ((z:beal_val) i w)`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
  EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_DECODE THEN
  MAP_EVERY EXISTS_TAC
   [`\(i:I) (w:beal_pc_samples).
        beal_stap_box_val (k:K ring) (:1) n b (ixsnd ((z:beal_val) i w)) one`;
    `G:I->(idx)group`; `ph:I->K->idx`] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `AB:beal_env`; `beal_cut_j c`;
    `z:beal_val`;
    `\u:idx. beal_stap_box_val (k:K ring) (:1) n b (ixsnd u) one`]
   BEAL_STAP_BASIC_ASSIGNS_POST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_SEES_ASSIGNS; beal_cone_env_typed;
      BEAL_CONE_ENVIRONMENT_PROD_REL; BEAL_CONE_ENV_ATOM;
      BEAL_CONE_SECTOR_LE_REFL];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[BEAL_STAP_BOX_VAL; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MONO THEN
    EXISTS_TAC `max d (&0)` THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[EVENTUALLY_MONO; IN_IMAGE]]);;

(* Injectivity of the coded residue map on a set of integers, from that of   *)
(* the residue map of Beal/beal_residue.ml                                   *)
let BEAL_STAP_EXACT_INJ_MOD = prove
 (`!(k:K ring) (m:num) s.
        number_field k /\ ~(m = 0) /\
        s SUBSET ring_carrier (ring_of_integers k) /\
        (!x y. x IN s /\ y IN s /\
               beal_residue_mod_o_map k m x = beal_residue_mod_o_map k m y
               ==> x = y)
        ==> !a b. a IN s /\ b IN s /\
                  beal_stap_mod_map k m a = beal_stap_mod_map k m b
                  ==> a = b`,
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP_EQ]);;

(* A sufficiently large fixed modulus suffices, uniformly in series;         *)
(* accuracy is measured by universal cost bound                              *)
let BEAL_PC_READ_TAP_MOD_UB = prove
 (`!(k:K ring) A c f (d:real) (e:real).
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        &0 < e
        ==> eventually
             (\m. !L:beal_series.
                     beal_pc_series L
                     ==> beal_pc_read_ub L (\i. A)
                           (beal_pc_read_tap_mod L k A c d 0 f)
                           (beal_pc_read_tap_mod L k A c d m f)
                           (\i. e))
             sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_MASK_UB_ANY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:K->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub")))) THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O) THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 1` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_GEN_TAC `L:beal_series` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_NE_ZERO; BEAL_PC_READ_TAP_MOD_EXACT] THEN
  REMOVE_THEN "ub" (MP_TAC o SPECL
   [`L:beal_series`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `\i:I. beal_stap_mod_map (k:K ring) m`;
    `\i:I. ring_additive_group
            (beal_stap_mod_ring (k:K ring)
               (beal_stap_seq (FST (L:beal_series)) i))`;
    `\i:I. beal_stap_mod_map (k:K ring)
            (beal_stap_seq (FST (L:beal_series)) i)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_STAP_MOD_MAP_ADDITIVE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_STAP_EXACT_INJ_MOD];
    ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_SEQ_NE_ZERO];
    ASM_SMT_TAC[BEAL_STAP_MOD_MAP_ADDITIVE; BEAL_STAP_SEQ_NE_ZERO]]);;

(* Exact sector taps supply masked taps on every finite additive image *)
let BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT = prove
 (`!(L:beal_series) (k:K ring) A c d f (G:I->(idx)group) ph.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i))
        ==> beal_pc_read_le
              (beal_pc_probe_read L (beal_cut_i c) G (\i. A)
                 (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                                     (vec 0) (beal_cone_up d))
                 (\i x. ph i (f x)))
              (beal_pc_read_tap_mod L k A c d 0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series) (\i. A)
      (beal_pc_read_tap_mod L (k:K ring) A c d 0 f)`
  MP_TAC THENL [ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_TAP_MOD_EXACT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups
      (\i:I. ring_additive_group
              (beal_stap_mod_ring (k:K ring)
                 (beal_stap_seq (FST (L:beal_series)) i))) /\
    (!i:I. group_homomorphism
            (ring_additive_group (ring_of_integers k),
             ring_additive_group
              (beal_stap_mod_ring (k:K ring)
                 (beal_stap_seq (FST (L:beal_series)) i)))
            (beal_stap_mod_map k (beal_stap_seq (FST L) i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_SEQ_NE_ZERO;
      BEAL_STAP_MOD_MAP_ADDITIVE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EXACT_SEES_MASK_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_IFF_UB_ZERO] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_OF_APPROX THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_MASK_UB_ANY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:K->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub")))) THEN
  REMOVE_THEN "ub" (MP_TAC o SPECL
   [`L:beal_series`;
    `\i:I. ring_additive_group
            (beal_stap_mod_ring (k:K ring)
               (beal_stap_seq (FST (L:beal_series)) i))`;
    `\i:I. beal_stap_mod_map (k:K ring)
            (beal_stap_seq (FST (L:beal_series)) i)`;
    `G:I->(idx)group`; `ph:I->K->idx`]) THEN
  ASM_SMT_TAC[BEAL_STAP_SEQ_TENDSTO; beal_pc_series; lib_tendsto;
    BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O; EVENTUALLY_MONO;
    BEAL_STAP_EXACT_INJ_MOD; BEAL_STAP_SEQ_NE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Sector taps realize their semantics, including exact taps.                *)
(* ------------------------------------------------------------------------- *)

(* The typing of x is a hypothesis: the right side does not give it *)
let BEAL_PC_WORLD_SEES_TAP_MOD = prove
 (`!(L:beal_series) (k:K ring) W A c d m f x.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_val (\i. beal_cone_env_carrier A) x
        ==> (beal_pc_world_sees W (beal_pc_read_tap_mod L k A c d m f) x <=>
             beal_pc_world_assigns L W (\i. A) x /\
             beal_pc_world_has_tap_mod L k W c d m (\i w. f (x i w)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP_MOD_NE_ZERO]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PC_WORLD_SEES_TAP_MOD_OF]] THEN
  DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_PC_READ_TAP_MOD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[beal_pc_world_has_tap_mod; BEAL_STAP_BASIC_ASSIGNS_POST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_MASK_LE_TAP_MOD_EXACT) THEN
  ASM_REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  ASM_SMT_TAC[BEAL_STAP_EXACT_SEES_MASK_READ; beal_pc_val]);;

(* ------------------------------------------------------------------------- *)
(* The order and the comap of sector taps.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_TAP_MOD_MONO = prove
 (`!(L:beal_series) (k:K ring) A c (d:real) (d':real) m f.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        d <= d'
        ==> beal_pc_read_le (beal_pc_read_tap_mod L k A c d m f)
                            (beal_pc_read_tap_mod L k A c d' m f)`,
  ASM_SMT_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_READ_NORMAL; BEAL_PC_READ_TAP_MOD;
    beal_pc_world_sees; BEAL_PC_WORLD_SEES_TAP_MOD;
    BEAL_PC_WORLD_HAS_TAP_MOD_MONO; NUMBER_FIELD_IMP_FIELD]);;

let BEAL_PC_READ_TAP_MOD_DVD = prove
 (`!(L:beal_series) (k:K ring) A c d (m:num) (m':num) f.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        m divides m'
        ==> beal_pc_read_le (beal_pc_read_tap_mod L k A c d m f)
                            (beal_pc_read_tap_mod L k A c d m' f)`,
  ASM_SMT_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_READ_NORMAL; BEAL_PC_READ_TAP_MOD;
    beal_pc_world_sees; BEAL_PC_WORLD_SEES_TAP_MOD;
    BEAL_PC_WORLD_HAS_TAP_MOD_DVD; NUMBER_FIELD_IMP_FIELD]);;

(* No hypothesis on the ultrafilter *)
let BEAL_PC_READ_TAP_MOD_LE_TAP = prove
 (`!(L:beal_series) (k:K ring) A c d m f.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f
        ==> beal_pc_read_le (beal_pc_read_tap_mod L k A c d m f)
                            (beal_pc_read_tap L (\i. A) (beal_cone_up d)
                                              (\i. f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "s") THEN
  BEAL_PC_NORMAL_TAC[] THEN REMOVE_THEN "s" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; beal_pc_envs] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_SEES_TAP_MOD_OF THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT THEN
  EXISTS_TAC `beal_cone_up d` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_CONE_TEMP_UP; REAL_LE_REFL;
               BEAL_STAP_BASIC_ASSIGNS_POST]);;

(* No hypothesis on the ultrafilter *)
let BEAL_PC_READ_TAP_MOD_NONPOS = prove
 (`!(L:beal_series) (k:K ring) A c d m f.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        d <= &0
        ==> beal_pc_read_tap_mod L k A c d m f = beal_pc_read_bot L (\i. A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_LE_ANTISYM THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [beal_pc_world_sees] THEN
    REWRITE_TAC[beal_pc_read_bot] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_SEES_TAP_MOD_OF THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_NONPOS THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_STAP_BASIC_ASSIGNS_POST];
    ASM_SMT_TAC[BEAL_PC_READ_BOT_LE; BEAL_PC_READ_TAP_MOD]]);;

(* g is local from B to A *)
let BEAL_PC_READ_COMAP_TAP_MOD = prove
 (`!(L:beal_series) (k:K ring) A B c d m f g.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier B) /\
        ~(beal_cone_env_carrier B = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        (!y. y IN beal_cone_env_carrier B
             ==> g y IN beal_cone_env_carrier A) /\
        beal_cone_env_local B A g /\
        beal_cone_env_typed A (beal_cut_i c) f
        ==> beal_pc_read_comap L (\i. A) (\i. B)
              (beal_pc_read_tap_mod L k A c d m f) (\i. g) =
            beal_pc_read_tap_mod L k B c d m (\y. f (g y))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `\i:I. (B:beal_env)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_COMAP; beal_pc_envs; BEAL_PC_READ_TAP_MOD];
    MATCH_MP_TAC BEAL_PC_READ_TAP_MOD THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_COMAP; beal_pc_envs; EVENTUALLY_TRUE;
    BEAL_PC_READ_TAP_MOD] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. beal_cone_env_carrier A)
                (\i w. (g:idx->idx) ((x:beal_val) i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_CONE_ENV_TYPED_COMP] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN
  BEAL_PC_MAP_TAC[]);;

type_invention_error := false;;
