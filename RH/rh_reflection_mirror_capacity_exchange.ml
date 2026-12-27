(* ========================================================================= *)
(* Exchange forces separation (the controlled vectors geometry bound in      *)
(* the capacity lemma of the ERH paper). In a CAT(0) metric space carrying   *)
(* a log price whose distance is the metric, a point whose addition does     *)
(* not increase the width of the image of the controls under an isometric    *)
(* plane is at distance at least 1 from the image of tip                     *)
(* (RH_REFLECTION_MIRROR_CAPACITY_SEPARATION: cone increment exchange with   *)
(* two symmetric tilted steps, submodularity, the semiperimeter bound,       *)
(* CAT(0) comparison and the vertical lemma).                                *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_width_law.ml,                           *)
(* Tensor/tr_schanuel_cat_basic.ml): the CAT(0) space is a metric m:X metric *)
(* with tr_schanuel_cat_space m; p is a log price on the sites X             *)
(* (tr_schanuel_tensor_price_is_price k p); that its distance is the metric  *)
(* is assumed on the points (mspace m); that f is an isometry is written     *)
(* out; the point is pt IN mspace m (o is a HOL constant); the controls are  *)
(* rh_reflection_mirror_controls As.                                         *)
(* No statement has a law of widths as a hypothesis: the proofs cite the     *)
(* width law RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW of                          *)
(* RH/rh_reflection_mirror_mean_width.ml (proved for all types), which       *)
(* this file needs.                                                          *)
(*  - rh_reflection_mirror_width_law_pair: in the proofs of                  *)
(*    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE and _EXCHANGE_OPPOSITE;  *)
(*  - rh_reflection_mirror_width_law_triple: in the proof of                 *)
(*    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE only;                    *)
(*  - rh_reflection_mirror_width_law_mono: in the proofs of                  *)
(*    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_OPPOSITE, _EXCHANGE_EXCHANGE    *)
(*    and _EXCHANGE_FREE; rh_reflection_mirror_width_law_submod: in that of  *)
(*    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_OPPOSITE;                       *)
(*  - the laws derived from the width law in                                 *)
(*    RH/rh_reflection_mirror_mean_width.ml:                                 *)
(*    RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT, and                          *)
(*    RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE (the flat width; cited in   *)
(*    the proof of the separation).                                          *)
(* The lemmas RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE,                 *)
(* _EXCHANGE_OPPOSITE, _EXCHANGE_EXCHANGE, _EXCHANGE_FREE and                *)
(* _EXCHANGE_TWO_STEPS are internal to the proof.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_width_law.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
needs "RH/rh_reflection_mirror_capacity_cone.ml";;
needs "RH/rh_reflection_mirror_capacity_vertical.ml";;
needs "RH/rh_reflection_mirror_mean_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE = prove
 (`!(k:A ring) (m:X metric) (p:(X)layout#(idx->A)->real) z a c.
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        z IN mspace m /\ a IN mspace m /\ c IN mspace m
        ==> rh_reflection_mirror_wid k p {z,a,c} -
            rh_reflection_mirror_wid k p {a,c} <=
            (mdist m (z,a) - mdist m (a,c) + mdist m (c,z)) / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `z:X`; `a:X`; `c:X`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_triple]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE
        [rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `a:X`; `c:X`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_pair]
      (CONJUNCT1(CONJUNCT2(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_OPPOSITE = prove
 (`!(k:A ring) (m:X metric) (p:(X)layout#(idx->A)->real) z a b b'.
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        z IN mspace m /\ a IN mspace m /\ b IN mspace m /\ b' IN mspace m /\
        mdist m (b,b') = mdist m (a,b) + mdist m (a,b')
        ==> mdist m (z,a) <=
            (rh_reflection_mirror_wid k p {z,a,b} -
             rh_reflection_mirror_wid k p {a,b}) +
            (rh_reflection_mirror_wid k p {z,a,b'} -
             rh_reflection_mirror_wid k p {a,b'})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`] (REWRITE_RULE
      [rh_reflection_mirror_width_law_mono]
      (el 3 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mono") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`] (REWRITE_RULE
      [rh_reflection_mirror_width_law_submod]
      (el 4 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "submod") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`] (REWRITE_RULE
      [rh_reflection_mirror_width_law_pair]
      (CONJUNCT1(CONJUNCT2(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pair") THEN
  USE_THEN "submod" (MP_TAC o SPECL [`{z:X,a,b}`; `{z:X,a,b'}`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN SET_TAC[]; DISCH_TAC] THEN
  USE_THEN "mono" (MP_TAC o SPECL [`{b:X,b'}`; `{z:X,a,b} UNION {z,a,b'}`]) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FINITE_UNION] THEN SET_TAC[];
    DISCH_TAC] THEN
  USE_THEN "mono" (MP_TAC o SPECL [`{z:X,a}`; `{z:X,a,b} INTER {z,a,b'}`]) THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; FINITE_INTER]);;

let RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_EXCHANGE = prove
 (`!(k:A ring) (p:(X)layout#(idx->A)->real) S a b c z.
        tr_schanuel_tensor_price_is_price k p /\ FINITE S /\
        rh_reflection_mirror_wid k p (c INSERT {a,b}) -
        rh_reflection_mirror_wid k p {a,b} =
        rh_reflection_mirror_wid k p (c INSERT ({a,b} UNION S)) -
        rh_reflection_mirror_wid k p ({a,b} UNION S) /\
        rh_reflection_mirror_wid k p (z INSERT ({a,b} UNION S)) -
        rh_reflection_mirror_wid k p ({a,b} UNION S) <= &0
        ==> rh_reflection_mirror_wid k p {z,a,b} -
            rh_reflection_mirror_wid k p {a,b} <=
            rh_reflection_mirror_wid k p {z,a,c} -
            rh_reflection_mirror_wid k p {a,c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`] (REWRITE_RULE
      [rh_reflection_mirror_width_law_mono]
      (el 3 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mono") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`;
                 `{z:X,a,b}`; `(z:X) INSERT ({a,b} UNION S)`; `c:X`]
                RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; FINITE_EMPTY] THEN SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`;
                 `{a:X,c}`; `(c:X) INSERT {a,b}`; `z:X`]
                RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:X) INSERT c INSERT {a,b} = c INSERT {z,a,b}` SUBST1_TAC THENL
   [SET_TAC[]; DISCH_TAC] THEN
  USE_THEN "mono" (MP_TAC o SPECL [`(c:X) INSERT ({a,b} UNION S)`;
                                   `(c:X) INSERT z INSERT ({a,b} UNION S)`]) THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_UNION; FINITE_EMPTY]);;

let RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_FREE = prove
 (`!(k:A ring) (m:X metric) (p:(X)layout#(idx->A)->real) S a b ob t.
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        tr_schanuel_cat_space m /\ FINITE S /\ ~(S = {}) /\
        a IN mspace m /\ b IN mspace m /\ ob IN mspace m /\
        &0 <= t /\ t <= &1 /\
        rh_reflection_mirror_wid k p (ob INSERT S) -
        rh_reflection_mirror_wid k p S <= &0
        ==> rh_reflection_mirror_wid k p
              (tr_schanuel_cat_chord m a ob t INSERT ({a,b} UNION S)) -
            rh_reflection_mirror_wid k p ({a,b} UNION S) <= &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `zz = tr_schanuel_cat_chord (m:X metric) a ob t` THEN
  SUBGOAL_THEN `(zz:X) IN mspace m` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`] (REWRITE_RULE
      [rh_reflection_mirror_width_law_mono]
      (el 3 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:X`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mono") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`;
                 `S:X->bool`; `{a:X,b} UNION S`; `ob:X`]
                RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; FINITE_EMPTY] THEN SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`;
                 `{a:X,ob}`; `(ob:X) INSERT ({a,b} UNION S)`; `zz:X`]
                RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; FINITE_EMPTY] THEN SET_TAC[];
    DISCH_TAC] THEN
  USE_THEN "mono" (MP_TAC o SPECL [`(zz:X) INSERT ({a,b} UNION S)`;
                                   `(zz:X) INSERT ob INSERT ({a,b} UNION S)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; FINITE_EMPTY] THEN SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:X metric`; `p:(X)layout#(idx->A)->real`;
                 `zz:X`; `a:X`; `ob:X`]
                RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE) THEN
  ASM_SMT_TAC[TR_SCHANUEL_CAT_DIST_CHORD_LEFT; TR_SCHANUEL_CAT_DIST_CHORD_RIGHT;
    MDIST_SYM]);;

let RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_TWO_STEPS = prove
 (`!(k:A ring) (m:X metric) (p:(X)layout#(idx->A)->real) S a b b' c c' ob.
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        tr_schanuel_cat_space m /\ FINITE S /\ ~(S = {}) /\
        a IN mspace m /\ b IN mspace m /\ b' IN mspace m /\
        c IN mspace m /\ c' IN mspace m /\ ob IN mspace m /\
        rh_reflection_mirror_wid k p (ob INSERT S) -
        rh_reflection_mirror_wid k p S <= &0 /\
        mdist m (b,b') = mdist m (a,b) + mdist m (a,b') /\
        mdist m (a,c) = mdist m (a,c') /\
        rh_reflection_mirror_wid k p (c INSERT {a,b}) -
        rh_reflection_mirror_wid k p {a,b} =
        rh_reflection_mirror_wid k p (c INSERT ({a,b} UNION S)) -
        rh_reflection_mirror_wid k p ({a,b} UNION S) /\
        rh_reflection_mirror_wid k p (c' INSERT {a,b'}) -
        rh_reflection_mirror_wid k p {a,b'} =
        rh_reflection_mirror_wid k p (c' INSERT ({a,b'} UNION S)) -
        rh_reflection_mirror_wid k p ({a,b'} UNION S)
        ==> mdist m (ob,a) pow 2 + mdist m (ob,a) pow 2 <=
            mdist m (ob,c) pow 2 + mdist m (ob,c') pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= &1
        ==> &2 * (&1 - t) * mdist m (a:X,ob) pow 2 <=
            mdist m (c,ob) pow 2 + mdist m (c',ob) pow 2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `zz = tr_schanuel_cat_chord (m:X metric) a ob t` THEN
    SUBGOAL_THEN
     `mdist m (a:X,c) + mdist m (a,c') <= mdist m (c,zz) + mdist m (c',zz)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `S:X->bool`;
                     `a:X`; `b:X`; `c:X`; `zz:X`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_EXCHANGE) THEN
      MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `S:X->bool`;
                     `a:X`; `b':X`; `c':X`; `zz:X`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_EXCHANGE) THEN
      MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_FREE) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:X metric`; `p:(X)layout#(idx->A)->real`;
                     `S:X->bool`; `a:X`; `b':X`; `ob:X`; `t:real`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_FREE) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:X metric`; `p:(X)layout#(idx->A)->real`;
                     `zz:X`; `a:X`; `c:X`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:X metric`; `p:(X)layout#(idx->A)->real`;
                     `zz:X`; `a:X`; `c':X`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_INC_LE) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:X metric`; `p:(X)layout#(idx->A)->real`;
                     `zz:X`; `a:X`; `b:X`; `b':X`]
                    RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_OPPOSITE) THEN
      ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mdist m (c:X,a) pow 2 + mdist m (c',a) pow 2 <=
      mdist m (c,zz) pow 2 + mdist m (c',zz) pow 2`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `mdist m (c:X,a) = mdist m (a,c) /\
                    mdist m (c':X,a) = mdist m (a,c')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MDIST_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(mdist m (a:X,c') + mdist m (a,c')) pow 2 <=
                    (mdist m (c,zz) + mdist m (c',zz)) pow 2`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_POW_LE2; MDIST_POS_LE];
        ALL_TAC] THEN
      MP_TAC(SPEC `mdist m (c:X,zz) - mdist m (c',zz)` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:X metric`; `a:X`; `ob:X`; `t:real`; `c:X`]
                  TR_SCHANUEL_CAT_CN) THEN
    MP_TAC(ISPECL [`m:X metric`; `a:X`; `ob:X`; `t:real`; `c':X`]
                  TR_SCHANUEL_CAT_CN) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `t * (mdist m (c:X,a) pow 2 + mdist m (c',a) pow 2 +
           &2 * (&1 - t) * mdist m (a,ob) pow 2) <=
      t * (mdist m (c,ob) pow 2 + mdist m (c',ob) pow 2)`
    MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL_EQ; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `mdist m (ob:X,a) = mdist m (a,ob) /\
                mdist m (ob:X,c) = mdist m (c,ob) /\
                mdist m (ob:X,c') = mdist m (c',ob)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MDIST_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = mdist m (a:X,ob) pow 2` THEN
  ABBREV_TAC `E = mdist m (c:X,ob) pow 2 + mdist m (c',ob) pow 2` THEN
  SUBGOAL_THEN `&0 <= D /\ &0 <= E` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "E"] THEN
    SIMP_TAC[REAL_LE_POW_2; REAL_LE_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `D + D <= E <=> ~(E < &2 * D)`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(&2 * D - E) / (&4 * D)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (&1 - (&2 * D - E) / (&4 * D)) * D = D + E / &2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < D` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]);;

let RH_REFLECTION_MIRROR_CAPACITY_SEPARATION = prove
 (`!(k:A ring) (m:X metric) (p:(X)layout#(idx->A)->real) (As:real^2->bool)
    (f:real^2->X) (pt:X).
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        tr_schanuel_cat_space m /\ pt IN mspace m /\
        rh_reflection_mirror_controls As /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        rh_reflection_mirror_wid k p (pt INSERT IMAGE f As) <=
        rh_reflection_mirror_wid k p (IMAGE f As)
        ==> &1 <= mdist m (pt,f rh_reflection_mirror_tip)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (As:real^2->bool) /\ ~(As = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_controls];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Ts. FINITE Ts
         ==> rh_reflection_mirror_wid (k:A ring) (p:(X)layout#(idx->A)->real)
               (IMAGE (f:real^2->X) Ts) =
             tr_tensor_flat_width Ts`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_CAPACITY_VERTICAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`As:real^2->bool`; `a:real^2`]
                RH_REFLECTION_MIRROR_CAPACITY_CONE_INCREMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cone"))) THEN
  REWRITE_TAC[rh_reflection_mirror_capacity_up_steps] THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_CAPACITY_EXCHANGE_TWO_STEPS THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `p:(X)layout#(idx->A)->real`; `IMAGE (f:real^2->X) As`;
    `(f:real^2->X)(a + d % vector[&2 * &1; &0])`;
    `(f:real^2->X)(a + d % vector[&2 * -- &1; &0])`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; REAL_ARITH `pt <= q ==> pt - q <= &0`;
    NORM_ARITH `dist(a + x:real^2,a + y) = norm(x - y)`;
    NORM_ARITH `dist(a:real^2,a + y) = norm y`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL] THEN
  SUBGOAL_THEN `vector[&2 * &1; &0] - vector[&2 * -- &1; &0]:real^2 = vector[&4; &0]`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_SUB_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; REAL_ARITH `x * x + &0 * &0 = x pow 2`;
    POW_2_SQRT_ABS] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[NORM_MUL; vector_norm; DOT_2; VECTOR_2];
    ASM_SMT_TAC[IMAGE_CLAUSES; IMAGE_UNION; FINITE_INSERT; FINITE_UNION; FINITE_EMPTY];
    ASM_SMT_TAC[IMAGE_CLAUSES; IMAGE_UNION; FINITE_INSERT; FINITE_UNION;
      FINITE_EMPTY]]);;
