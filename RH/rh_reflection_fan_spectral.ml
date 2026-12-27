(* ========================================================================= *)
(* Spectral slicing (RH_FAN_DECOMPOSE). Composing the affine cuts of a       *)
(* virtual spectral algebra along a half-space search tree of a fan          *)
(* decomposes the identity linearly among the bins of the fan, compatibly    *)
(* with every level of spectra (neither idempotence nor commutation of the   *)
(* cuts is needed).                                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Fans: RH/rh_reflection_fan_basic.ml and                                *)
(*    RH/rh_reflection_fan_tree.ml: a fan is the data n x y cut with         *)
(*    rh_fan n x y cut; its bins are the set rh_fan_bins n of rh_fan_bin,    *)
(*    the sides of the bin i are rh_fan_sides n x y cut i.                   *)
(*  - A spectral algebra is (k, A, alg, spec) with                           *)
(*    rh_spectral_algebra k m A alg spec                                     *)
(*    (RH/rh_activation_transfer_defs.ml). The linear operators on A are     *)
(*    functions B->B that are module homomorphisms of                        *)
(*    algebra_module (k,A) alg (as in RH/rh_clock_tag_cuts.ml); the sum      *)
(*    over the bins is ring_sum A (rh_fan_bins n). That the coordinate of P  *)
(*    along v is not negative is                                             *)
(*    lib_ereal_le (lib_ereal (&0)) (rh_momentum_coord P v).                 *)
(*  - Elements z of A are in the carrier; the bin operators are given on     *)
(*    the bins of rh_fan_bins n. The lemma RH_FAN_DECOMPOSE_AUX is internal. *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_FAN_SPECTRAL_NEG_LEMMA = prove
 (`!t. lib_ereal_le (lib_ereal (&0)) (lib_ereal_neg t) <=>
       lib_ereal_le t (lib_ereal (&0))`,
  ASM_SMT_TAC[LIB_EREAL_LE_NEG; lib_ereal_neg]);;

let RH_FAN_SPECTRAL_HOM_LEMMA = prove
 (`!(k:K ring) (A:B ring) alg f g.
        ring_homomorphism (k,A) alg
        ==> module_homomorphism k
              (algebra_module (k,A) alg,algebra_module (k,A) alg)
              (\z. ring_0 A) /\
            (module_homomorphism k
               (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
             module_homomorphism k
               (algebra_module (k,A) alg,algebra_module (k,A) alg) g
             ==> module_homomorphism k
                   (algebra_module (k,A) alg,algebra_module (k,A) alg)
                   (\z. ring_add A (f z) (g z)) /\
                 module_homomorphism k
                   (algebra_module (k,A) alg,algebra_module (k,A) alg)
                   (\z. f (g z))) /\
            (module_homomorphism k
               (algebra_module (k,A) alg,algebra_module (k,A) alg) f
             ==> !z. z IN ring_carrier A ==> f z IN ring_carrier A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `algebra_module (k:K ring,A:B ring) alg`;
                   `algebra_module (k:K ring,A:B ring) alg`]
                  MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE];
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `ring_additive_group (A:B ring)`;
                     `\a x. ring_mul (A:B ring) ((alg:K->B) a) x`;
                     `ring_additive_group (A:B ring)`;
                     `\a x. ring_mul (A:B ring) ((alg:K->B) a) x`;
                     `f:B->B`; `g:B->B`] MODULE_HOMOMORPHISM_GROUP_MUL) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
      ASM_REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP];
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; o_DEF]];
    ASM_SIMP_TAC[module_homomorphism; group_homomorphism; algebra_module;
      RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]]);;

let RH_FAN_SPECTRAL_SPLIT = prove
 (`!(k:K ring) m (A:B ring) alg spec.
        rh_spectral_algebra k m A alg spec
        ==> !(u:real^2) (t:real).
              ?L R. module_homomorphism k
                      (algebra_module (k,A) alg,algebra_module (k,A) alg) L /\
                    module_homomorphism k
                      (algebra_module (k,A) alg,algebra_module (k,A) alg) R /\
                    (!x. x IN ring_carrier A ==> ring_add A (L x) (R x) = x) /\
                    (!i x. x IN ring_carrier A
                           ==> spec i (L x) SUBSET
                               spec i x INTER
                               {P | lib_ereal_le (rh_momentum_coord P u)
                                                 (lib_ereal t)}) /\
                    (!i x. x IN ring_carrier A
                           ==> spec i (R x) SUBSET
                               spec i x INTER
                               {P | lib_ereal_le (lib_ereal t)
                                                 (rh_momentum_coord P u)})`,
  ASM_SMT_TAC[rh_spectral_algebra]);;

let RH_FAN_DECOMPOSE_AUX = prove
 (`!n (x:real^2) (y:real^2) cut path d.
     rh_fan_search n x y cut path d
     ==> !(k:K ring) m (A:B ring) alg spec a.
           rh_spectral_algebra k m A alg spec /\
           module_homomorphism k
             (algebra_module (k,A) alg,algebra_module (k,A) alg) a /\
           (!j z. z IN ring_carrier A
                  ==> spec j (a z) SUBSET
                      spec j z INTER
                      {P | !v. v IN path
                               ==> lib_ereal_le (lib_ereal (&0))
                                                (rh_momentum_coord P v)})
           ==> ?pj:rh_fan_bin->B->B.
                 (!i. i IN rh_fan_bins n
                      ==> module_homomorphism k
                            (algebra_module (k,A) alg,
                             algebra_module (k,A) alg) (pj i)) /\
                 (!z. z IN ring_carrier A
                      ==> ring_sum A (rh_fan_bins n) (\i. pj i z) = a z) /\
                 (!i j z. i IN rh_fan_bins n /\ z IN ring_carrier A
                          ==> spec j (pj i z) SUBSET
                              spec j z INTER
                              {P | !v. v IN rh_fan_sides n x y cut i
                                       ==> lib_ereal_le (lib_ereal (&0))
                                             (rh_momentum_coord P v)})`,
  MATCH_MP_TAC RH_FAN_SEARCH_INDUCT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                         `pth:real^2->bool`; `d:num`; `i0:rh_fan_bin`] THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ha"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `a:B->B`; `a:B->B`]
                  RH_FAN_SPECTRAL_HOM_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `\i:rh_fan_bin. if i = i0 then (a:B->B) else (\z. ring_0 A)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[COND_RATOR; RING_SUM_DELTA];
      ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_SPEC_ZERO]];
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                         `pth:real^2->bool`; `d:num`; `v:real^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "plus") (LABEL_TAC "minus"))) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ha"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`v:real^2`; `&0`] o
                MATCH_MP RH_FAN_SPECTRAL_SPLIT) THEN
    DISCH_THEN(X_CHOOSE_THEN `Lh:B->B` (X_CHOOSE_THEN `Rh:B->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hL")
          (LABEL_TAC "hR"))))))) THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `a:B->B`; `a:B->B`]
                  RH_FAN_SPECTRAL_HOM_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ca"))) THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `Lh:B->B`; `a:B->B`]
                  RH_FAN_SPECTRAL_HOM_LEMMA) THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `Rh:B->B`; `a:B->B`]
                  RH_FAN_SPECTRAL_HOM_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "minus" (MP_TAC o SPECL
     [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
      `spec:num->B->momentum->bool`; `\z:B. (Lh:B->B) (a z)`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["hL"; "ha"; "ca"] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; FORALL_IN_INSERT;
        RH_MOMENTUM_COORD_NEG; RH_FAN_SPECTRAL_NEG_LEMMA] THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `pm:rh_fan_bin->B->B` STRIP_ASSUME_TAC)] THEN
    REMOVE_THEN "plus" (MP_TAC o SPECL
     [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
      `spec:num->B->momentum->bool`; `\z:B. (Rh:B->B) (a z)`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["hR"; "ha"; "ca"] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; FORALL_IN_INSERT] THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `pp:rh_fan_bin->B->B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `!i z. i IN rh_fan_bins n /\ z IN ring_carrier A
            ==> (pm:rh_fan_bin->B->B) i z IN ring_carrier A /\
                (pp:rh_fan_bin->B->B) i z IN ring_carrier A`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MAP_EVERY (fun f -> MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; f; f]
                                   RH_FAN_SPECTRAL_HOM_LEMMA))
        [`(pm:rh_fan_bin->B->B) i`; `(pp:rh_fan_bin->B->B) i`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\i:rh_fan_bin z:B. ring_add A ((pm:rh_fan_bin->B->B) i z)
                                              ((pp:rh_fan_bin->B->B) i z)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                     `(pm:rh_fan_bin->B->B) i`; `(pp:rh_fan_bin->B->B) i`]
                    RH_FAN_SPECTRAL_HOM_LEMMA) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_ADD; RH_FAN_BIN_CARD];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      TRANS_TAC SUBSET_TRANS `(spec:num->B->momentum->bool) j ((pm:rh_fan_bin->B->B)
        i z) UNION spec j ((pp:rh_fan_bin->B->B) i z)` THEN
      ASM_SIMP_TAC[UNION_SUBSET]]]);;

let RH_FAN_DECOMPOSE = prove
 (`!n (x:real^2) (y:real^2) cut (k:K ring) m (A:B ring) alg spec.
        rh_fan n x y cut /\ rh_spectral_algebra k m A alg spec
        ==> ?pj:rh_fan_bin->B->B.
              (!i. i IN rh_fan_bins n
                   ==> module_homomorphism k
                         (algebra_module (k,A) alg,algebra_module (k,A) alg)
                         (pj i)) /\
              (!z. z IN ring_carrier A
                   ==> ring_sum A (rh_fan_bins n) (\i. pj i z) = z) /\
              (!i j z. i IN rh_fan_bins n /\ z IN ring_carrier A
                       ==> spec j (pj i z) SUBSET
                           spec j z INTER
                           {P | !v. v IN rh_fan_sides n x y cut i
                                    ==> lib_ereal_le (lib_ereal (&0))
                                          (rh_momentum_coord P v)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`; `n + 2`]
               RH_FAN_SEARCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `n + 2` LT_POW2_REFL) THEN ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_FAN_DECOMPOSE_AUX) THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_ID]);;
