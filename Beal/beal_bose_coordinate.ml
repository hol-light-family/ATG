(* ========================================================================= *)
(* The query of a shape is the family of the scalar queries of its           *)
(* coordinates, with the scores multiplied by the weights: for the readings  *)
(* (BEAL_LM_BOSE_IMPL_READ_COORD), for the worlds                            *)
(* (BEAL_LM_BOSE_IMPL_HAS_QUERY_COORD) and for the capacities                *)
(* (BEAL_LM_BOSE_IMPL_CAP_QUERY).                                            *)
(*                                                                           *)
(*   BEAL_LM_BOSE_IMPL_SCORE_MUL, _SCORE_POW                                 *)
(*                                the scores of products and of powers       *)
(*   BEAL_LM_BOSE_IMPL_REALIZES_SCALAR, _REALIZES_SELECT                     *)
(*                                what the readings of a scalar query and of *)
(*                                the query of a shape realize               *)
(*   BEAL_LM_BOSE_IMPL_READ_COORD the coordinates, for the readings          *)
(*   BEAL_LM_BOSE_IMPL_TAP_LE_ASK the tap lies below the scalar query        *)
(*   BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO, _HAS_QUERY_COORD                      *)
(*                                the coordinates, for the worlds (at the    *)
(*                                origin, at any point)                      *)
(*   BEAL_LM_BOSE_IMPL_ISO_ATOM, _LEN_EQ_OF_EQUIV                            *)
(*                                bijections: the atom environments, the     *)
(*                                lengths of probes                          *)
(*   BEAL_LM_BOSE_IMPL_LEN_COORD  the coordinates, for the lengths           *)
(*   BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_QUERY, _CAP_EQ_LEN_ASK                     *)
(*                                capacities as lengths                      *)
(*   BEAL_LM_BOSE_IMPL_CAP_QUERY  the coordinates, for the capacities        *)
(* The file has no definition.                                               *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose.ml, Beal/beal_bose_shears.ml,                 *)
(* Beal/beal_bose_floor.ml.                                                  *)
(* - The coordinates of a shape S are indexed by                             *)
(*   {d | d < beal_prof_shape_dim S}; the score of the coordinate d is       *)
(*   &(beal_prof_shape_w S d) * s; the coordinate d of f i z is              *)
(*   beal_prof_shape_vec S (beal_lm_r Lm i) (f i z) d; the sup of readings   *)
(*   over the coordinates is beal_pc_read_fsup .. {d | d < dim}, the sum of  *)
(*   asymptotic quantities the pointwise sum.                                *)
(* - BEAL_LM_BOSE_IMPL_REALIZES_SCALAR: x is x:(B)beal_lm_iota->idx->B with  *)
(*   values in beal_lm_s Lm i on the carriers at every i.                    *)
(* - BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO, _HAS_QUERY_COORD: the left sides are  *)
(*   normalized probes and the right sides are vacuous for a shape of        *)
(*   dimension 0, so beal_pc_world (beal_lm_series Lm) W and the typing of x *)
(*   are hypotheses.                                                         *)
(* - BEAL_LM_BOSE_IMPL_ISO_ATOM, _LEN_EQ_OF_EQUIV are about ANY series       *)
(*   (K:beal_series, net u); the bijections are e with BIJ (e i) on the      *)
(*   carriers. In _LEN_EQ_OF_EQUIV the hypothesis on the worlds is asked for *)
(*   the worlds of the series and the typed values only.                     *)
(* - The cost laws (Beal/beal_cone.ml) are loaded through                    *)
(*   Beal/beal_bose_floor.ml.                                                *)
(* BEAL_LM_BOSE_IMPL_HAS_QUERY_COORD and BEAL_LM_BOSE_IMPL_CAP_QUERY have    *)
(* exactly the text of the conjuncts of beal_lm_query_laws                   *)
(* (Beal/beal_bose.ml) under the hypothesis beal_lm_local_model p Lm.        *)
(* Inputs: Beal/beal_bose_floor.ml.                                          *)
(* Lemmas of the proofs:                                                     *)
(* BEAL_BOSE_COORDINATE_REALIZES_COORD (the scalar reading of one            *)
(* coordinate), _CODE_MK (a code from its coordinates below the dimension),  *)
(* _OF_COORDS (a value is typed and placed if its coordinates are),          *)
(* _HAS_OF_ASSIGNS (BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO for an assigned value), *)
(* BEAL_BOSE_COORDINATE_IXN, _BIJ (the coordinates as a bijection onto the   *)
(* tuples indexed by ixnums (dim S)), _TAP_LE_PI (the tap at the origin lies *)
(* below a tuple of probes above their taps; any series), _HAS_PI.           *)
(* Proofs: the sup of readings and the sums over the coordinates are indexed *)
(* by {d | d < dim S}, the tuple probe of BEAL_LM_BOSE_IMPL_LEN_COORD by the *)
(* codes ixnums (dim S) (its index type is a set of idx): the sum is         *)
(* reindexed by Ixn. In BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO the value with      *)
(* given coordinates is the code of beal_prof_shape_mk of the restricted     *)
(* vector. In BEAL_LM_BOSE_IMPL_REALIZES_SCALAR the element x i z of the     *)
(* stage ring is the vector of the shape Beal_shape_id with this coordinate  *)
(* 0.                                                                        *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_floor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_LM_BOSE_IMPL_SCORE_MUL = prove
 (`!p (Lm:beal_lm) u v s t.
        beal_lm_local_model p Lm /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        v IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        beal_cone_pm_av (beal_lm_pm Lm) v = exp(--t)
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u v) =
            exp(--(s + t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  REWRITE_TAC[nonarchimedean_absolute_value] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let BEAL_LM_BOSE_IMPL_SCORE_POW = prove
 (`!p (Lm:beal_lm) u s (m:num).
        beal_lm_local_model p Lm /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s)
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u m) =
            exp(--(&m * s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  REWRITE_TAC[nonarchimedean_absolute_value] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; GSYM REAL_EXP_N] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs. The first four are stated and proved in             *)
(* Beal/beal_bose_floor.ml too, under the names BEAL_BOSE_FLOOR_.. (they     *)
(* are repeated here).                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_REALIZES_SCALAR = prove
 (`!p (Lm:beal_lm) si c s u A f x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
        (!i z. z IN (beal_cone_env_carrier (A i)) ==> x i z IN beal_lm_s Lm i) /\
        eventually
         (\i. !z. z IN (beal_cone_env_carrier (A i))
                  ==> beal_lm_pi Lm i (x i z) = f i z)
         beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c s) f)
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                     (beal_cone_leg_power (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                        (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `c:real^2`;
    `s:real`; `u:B`; `A:(B)beal_lm_iota->beal_env`;
    `f:(B)beal_lm_iota->idx->idx`;
    `\(i:(B)beal_lm_iota) (z:idx) (d:num).
        if d = 0 then (x:(B)beal_lm_iota->idx->B) i z
        else ring_0 (beal_lm_bose_impl_stage (Lm:beal_lm) i)`]
   BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED) THEN
  ASM_REWRITE_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask;
                  BEAL_PROF_SHAPE_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO) o check (is_forall o snd o dest_abs o lhand o concl)) THEN
    X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:idx` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_map; beal_prof_shape_vec] THEN
    X_GEN_TAC `d:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`] BEAL_LM_BOSE_IMPL_WEIGHTED_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

let BEAL_LM_BOSE_IMPL_REALIZES_SELECT = prove
 (`!p (Lm:beal_lm) si S c s u A f.
        beal_lm_local_model p Lm /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_query Lm si S (vec 0) c s) f)
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                     (beal_lm_bose_impl_weighted Lm (beal_cone_env_carrier (A i))
                        S u (\z. beal_lm_bose_impl_select Lm i S (f i z)))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `c:real^2`;
    `s:real`; `u:B`; `A:(B)beal_lm_iota->beal_env`;
    `f:(B)beal_lm_iota->idx->idx`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_bose_impl_select (Lm:beal_lm) i S
          ((f:(B)beal_lm_iota->idx->idx) i z)`]
   BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED) THEN
  ASM_SIMP_TAC[ALWAYS_EVENTUALLY]);;

(* the scalar query of coordinate d, read along the coordinate of f,         *)
(* realizes the power leg of the coordinate d of the chosen lifts (from      *)
(* BEAL_LM_BOSE_IMPL_REALIZES_SCALAR; the step of                            *)
(* BEAL_LM_BOSE_IMPL_READ_COORD)                                             *)
let BEAL_BOSE_COORDINATE_REALIZES_COORD = prove
 (`!p (Lm:beal_lm) si S c s A f d.
        beal_lm_local_model p Lm /\ &0 <= s /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c (&(beal_prof_shape_w S d) * s))
                 (\i z. beal_prof_shape_vec S (beal_lm_r Lm i) (f i z) d))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_leg_power (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i))
                        (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                               (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                                  (beal_cone_pm_scl (beal_lm_pm Lm) s)
                                  (beal_prof_shape_w S d))
                               (beal_lm_bose_impl_select Lm i S (f i z) d)))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `c:real^2`;
    `&(beal_prof_shape_w S d) * s`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_cone_pm_scl (beal_lm_pm Lm) s) (beal_prof_shape_w S d)`;
    `A:(B)beal_lm_iota->beal_env`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_prof_shape_vec S (beal_lm_r (Lm:beal_lm) i)
          ((f:(B)beal_lm_iota->idx->idx) i z) d`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_bose_impl_select (Lm:beal_lm) i S
          ((f:(B)beal_lm_iota->idx->idx) i z) d`]
   BEAL_LM_BOSE_IMPL_REALIZES_SCALAR) THEN
  ASM_SIMP_TAC[RING_POW; REAL_LE_MUL; REAL_POS; BEAL_CONE_PM_SCL;
               BEAL_PROF_SHAPE_VEC_IN_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_SCORE_POW THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    REWRITE_TAC[beal_cone_env_typed] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`i:(B)beal_lm_iota`; `z:idx`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
      `(f:(B)beal_lm_iota->idx->idx) i z`] BEAL_LM_BOSE_IMPL_SELECT) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_CARRIER; BEAL_LM_BOSE_IMPL_STAGE];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM BEAL_LM_BOSE_IMPL_PI_SELECT;
                 BEAL_PROF_SHAPE_COORD_MAP]]);;

let BEAL_LM_BOSE_IMPL_READ_COORD = prove
 (`!p (Lm:beal_lm) si S c s A f.
        beal_lm_local_model p Lm /\ &0 <= s /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_probe_read (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
              (beal_lm_query Lm si S (vec 0) c s) f =
            beal_pc_read_fsup (beal_lm_series Lm) A
              {d | d < beal_prof_shape_dim S}
              (\d. beal_pc_probe_read (beal_lm_series Lm) si
                     (\i. ring_additive_group (beal_lm_r Lm i)) A
                     (beal_lm_ask Lm si (vec 0) c
                        (&(beal_prof_shape_w S d) * s))
                     (\i z. beal_prof_shape_vec S (beal_lm_r Lm i)
                              (f i z) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  (* the reading of the query is realized by the weighted leg of the chosen *)
  (* lifts, the sup of the readings of the coordinates by the sum of the    *)
  (* power legs                                                             *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `c:real^2`;
    `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `A:(B)beal_lm_iota->beal_env`; `f:(B)beal_lm_iota->idx->idx`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `A:(B)beal_lm_iota->beal_env`;
    `{d | d < beal_prof_shape_dim S}`;
    `\d. beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
           (\i. ring_additive_group (beal_lm_r Lm i)) A
           (beal_lm_ask Lm si (vec 0) c (&(beal_prof_shape_w S d) * s))
           (\i z. beal_prof_shape_vec S (beal_lm_r Lm i)
                    ((f:(B)beal_lm_iota->idx->idx) i z) d)`;
    `\(d:num) (i:(B)beal_lm_iota).
        beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm))
          (beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i))
          (beal_cone_leg_power (beal_lm_pm Lm)
             (beal_cone_env_carrier (A i))
             (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                    (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                       (beal_cone_pm_scl (beal_lm_pm Lm) s)
                       (beal_prof_shape_w S d))
                    (beal_lm_bose_impl_select Lm i S
                       ((f:(B)beal_lm_iota->idx->idx) i z) d)))
          c`]
   BEAL_PC_READ_REALIZES_FINSET_SUP) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_LM_SERIES_CLAUSES; BEAL_PC_PROBE_READ;
               BEAL_LM_ASK; RING_ADDITIVE_GROUP;
               BEAL_PROF_SHAPE_VEC_IN_CARRIER; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_POWER; BEAL_BOSE_COORDINATE_REALIZES_COORD] THEN
  DISCH_THEN(fun rs -> DISCH_THEN(fun rq ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_EQ_OF_REALIZES (CONJ rq rs)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_PROBE_READ;
               BEAL_PROF_SHAPE_XGROUP; FINITE_NUMSEG_LT; BEAL_CONE_BODY_SUM;
               BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_PC_PROBE_READ; BEAL_LM_ASK;
                 RING_ADDITIVE_GROUP; BEAL_PROF_SHAPE_VEC_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[] THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ; beal_lm_bose_impl_obs] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_AT_SITE_SUM THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER]);;

let BEAL_LM_BOSE_IMPL_TAP_LE_ASK = prove
 (`!p (Lm:beal_lm) si a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) a)
              (beal_lm_ask Lm si a c s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real^2`;
    `c:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_TAP_LE_QUERY) THEN
  ASM_REWRITE_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask]);;

(* an element of the carrier is the code of its coordinates below the        *)
(* dimension                                                                 *)
let BEAL_BOSE_COORDINATE_CODE_MK = prove
 (`!S (r:(idx)ring) c.
        c IN beal_prof_shape_x S r
        ==> beal_prof_shape_code S
              (beal_prof_shape_mk S r
                 (RESTRICTION {d | d < beal_prof_shape_dim S}
                    (beal_prof_shape_vec S r c))) = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  SUBGOAL_THEN
   `beal_prof_shape_mk S (r:(idx)ring)
      (RESTRICTION {d | d < beal_prof_shape_dim S}
         (beal_prof_shape_vec S r c)) =
    beal_prof_shape_mk S r (beal_prof_shape_vec S r c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_mk; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_MK_COORD]]);;

(* a value in the carrier of a shape is typed and placed at a if all its     *)
(* coordinates are (any series)                                              *)
let BEAL_BOSE_COORDINATE_OF_COORDS = prove
 (`!(L:beal_series) W si a S (r:I->(idx)ring) x.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_val (\i. beal_prof_shape_x S (r i)) x /\
        (!d. d < beal_prof_shape_dim S
             ==> beal_pc_world_typed L W si
                   (\i z. beal_prof_shape_vec S (r i) (x i z) d) /\
                 beal_pc_world_at L W a
                   (\i z. beal_prof_shape_vec S (r i) (x i z) d))
        ==> beal_pc_world_typed L W si x /\ beal_pc_world_at L W a x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:beal_val) =
    (\i w. beal_prof_shape_code S
            (beal_prof_shape_mk S ((r:I->(idx)ring) i)
               (RESTRICTION {d | d < beal_prof_shape_dim S}
                  (beal_prof_shape_vec S (r i) (x i w)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC BEAL_BOSE_COORDINATE_CODE_MK THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the code and the vector are two maps of the tuple of the coordinates *)
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MAP THEN
    MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MAP THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_PI; FINITE_NUMSEG_LT; IN_ELIM_THM];
    MATCH_MP_TAC BEAL_PC_WORLD_AT_MAP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_AT_MAP THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_PI; FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

(* BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO for a value that the world assigns on    *)
(* the atom environment                                                      *)
let BEAL_BOSE_COORDINATE_HAS_OF_ASSIGNS = prove
 (`!p (Lm:beal_lm) W si S c s x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_pc_world (beal_lm_series Lm) W /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\
        beal_pc_world_assigns (beal_lm_series Lm) W
          (\i. beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r Lm i))) x
        ==> (beal_pc_world_has W (beal_lm_query Lm si S (vec 0) c s) x <=>
             !d. d < beal_prof_shape_dim S
                 ==> beal_pc_world_has W
                       (beal_lm_ask Lm si (vec 0) c
                          (&(beal_prof_shape_w S d) * s))
                       (\i z. beal_prof_shape_vec S (beal_lm_r Lm i)
                                (x i z) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PROF_SHAPE_XGROUP]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S (vec 0) c s`;
    `W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`]
   BEAL_BOSE_FLOOR_SEES_TEST) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP; beal_pc_world_has] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `c:real^2`;
    `s:real`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si
        (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_READ_COORD) THEN
  ASM_REWRITE_TAC[BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE] THEN
  REWRITE_TAC[beal_lm_bose_impl_test; BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_pc_read_fsup; beal_pc_read_bot; IN_ELIM_THM;
              BEAL_CONE_ENV_ATOM] THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees; beal_pc_world_has]
                BEAL_PC_WORLD_SEES_READ;
               BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
               BEAL_LM_SERIES_CLAUSES; RING_ADDITIVE_GROUP;
               BEAL_PROF_SHAPE_VEC_IN_CARRIER]);;

let BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO = prove
 (`!p (Lm:beal_lm) W si S c s x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_pc_world (beal_lm_series Lm) W /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
        ==> (beal_pc_world_has W (beal_lm_query Lm si S (vec 0) c s) x <=>
             !d. d < beal_prof_shape_dim S
                 ==> beal_pc_world_has W
                       (beal_lm_ask Lm si (vec 0) c
                          (&(beal_prof_shape_w S d) * s))
                       (\i z. beal_prof_shape_vec S (beal_lm_r Lm i)
                                (x i z) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MATCH_MP_TAC(TAUT
   `!a. (l ==> a) /\ (r ==> a) /\ (a ==> (l <=> r)) ==> (l <=> r)`) THEN
  EXISTS_TAC
   `beal_pc_world_assigns (beal_lm_series (Lm:beal_lm)) W
      (\i. beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r Lm i))) x` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_world_has] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `c:real^2`;
      `s:real`] BEAL_LM_BOSE_IMPL_TAP_ZERO_LE) THEN
    ASM_REWRITE_TAC[beal_pc_probe_le] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`]) THEN
    ASM_SIMP_TAC[BEAL_BOSE_FLOOR_TAP_ZERO; BEAL_PROF_SHAPE_XGROUP];
    (* each coordinate is typed and placed at the origin: below its ask *)
    DISCH_TAC THEN ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_ATOM] THEN
    MATCH_MP_TAC BEAL_BOSE_COORDINATE_OF_COORDS THEN
    MAP_EVERY EXISTS_TAC [`S:beal_shape`; `beal_lm_r (Lm:beal_lm)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (vec 0)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_PC_WORLD_HAS_MONO)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TAP_LE_ASK; REAL_LE_MUL; REAL_POS;
                 BEAL_PC_WORLD_HAS_TAP; RING_ADDITIVE_GROUP; beal_pc_val;
                 BEAL_PROF_SHAPE_VEC_IN_CARRIER];
    DISCH_TAC THEN MATCH_MP_TAC BEAL_BOSE_COORDINATE_HAS_OF_ASSIGNS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* the text of a conjunct of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_HAS_QUERY_COORD = prove
 (`!p (Lm:beal_lm) W si S a c s x.
        beal_lm_local_model p Lm /\
        &0 <= s /\
        beal_pc_world (beal_lm_series Lm) W /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
        ==> (beal_pc_world_has W (beal_lm_query Lm si S a c s) x <=>
             !d. d < beal_prof_shape_dim S
                 ==> beal_pc_world_has W
                       (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s))
                       (\i z. beal_prof_shape_vec S (beal_lm_r Lm i) (x i z) d))`,
  REPEAT STRIP_TAC THEN
  (* the floor is moved to the origin, for the query and for the asks *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`] BEAL_LM_BOSE_IMPL_HAS_SHIFT_QUERY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[GSYM beal_lm_ask] (SPEC `Beal_shape_id` th))) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[BEAL_PC_WORLD_SHIFT]);;

(* any net *)
let BEAL_LM_BOSE_IMPL_ISO_ATOM = prove
 (`!(u:(I)net) si (X:I->idx->bool) Y e.
        (!i. BIJ (e i) (X i) (Y i))
        ==> eventually
             (\i. beal_cone_env_is_iso (beal_cone_env_atom si (X i))
                                       (beal_cone_env_atom si (Y i)) (e i))
             u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `i:I` THEN
  ASM_REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_ATOM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN SMT_TAC[]);;

(* any series *)
let BEAL_LM_BOSE_IMPL_LEN_EQ_OF_EQUIV = prove
 (`!(K:beal_series) si X Y P Q e.
        beal_pc_series K /\ beal_pc_probe K si X P /\
        beal_pc_probe K si Y Q /\
        beal_pc_probe_le (beal_pc_probe_tap K si X (vec 0)) P /\
        beal_pc_probe_le (beal_pc_probe_tap K si Y (vec 0)) Q /\
        (!i. BIJ (e i) (group_carrier (X i)) (group_carrier (Y i))) /\
        (!W x. beal_pc_world K W /\
               beal_pc_val (\i. group_carrier (X i)) x
               ==> (beal_pc_world_has W P x <=>
                    beal_pc_world_has W Q (\i z. e i (x i z))))
        ==> beal_asym_eq (FST K) (beal_pc_probe_len K si X P)
                                 (beal_pc_probe_len K si Y Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (X:I->(idx)group) /\ beal_pc_groups (Y:I->(idx)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. z IN group_carrier ((X:I->(idx)group) i)
          ==> (e:I->idx->idx) i z IN group_carrier ((Y:I->(idx)group) i)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ]) THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i. beal_cone_env_local
            (beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i)))
            (beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i)))
            ((e:I->idx->idx) i))
     (FST (K:beal_series))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i))`;
      `si:beal_sector`; `group_carrier ((Y:I->(idx)group) i)`;
      `(e:I->idx->idx) i`] BEAL_CONE_ENV_LOCAL_ATOM) THEN
    ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_read (K:beal_series) si Y
      (\i. beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i)))
      Q (e:I->idx->idx) =
    beal_pc_probe_read K si X
      (\i. beal_cone_env_atom si (group_carrier (X i))) P (\i x. x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM beal_lm_bose_impl_test] THEN
    MATCH_MP_TAC BEAL_PC_READ_EXT THEN
    MAP_EVERY EXISTS_TAC
     [`K:beal_series`;
      `\i:I. beal_cone_env_atom si
               (group_carrier ((X:I->(idx)group) i))`] THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
      ASM_SIMP_TAC[BEAL_BOSE_FLOOR_ENVS_ATOM; BEAL_CONE_ENV_ATOM];
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN
    MAP_EVERY X_GEN_TAC [`W:(A,I)beal_pc_world`; `x:beal_val`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`W:(A,I)beal_pc_world`; `x:beal_val`]) THEN
    ASM_SIMP_TAC[beal_pc_world_has; beal_pc_world_sees;
                 BEAL_BOSE_FLOOR_SEES_TEST;
                 REWRITE_RULE[beal_pc_world_sees; beal_pc_world_has]
                   BEAL_PC_WORLD_SEES_READ;
                 BEAL_BOSE_FLOOR_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
                 BEAL_LM_BOSE_IMPL_ETYPE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                 `P:beal_probe`] BEAL_LM_BOSE_IMPL_COST_TEST) THEN
  MP_TAC(ISPECL [`K:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                 `Q:beal_probe`] BEAL_LM_BOSE_IMPL_COST_TEST) THEN
  MP_TAC(ISPECL
   [`K:beal_series`;
    `\i:I. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i))`;
    `\i:I. beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i))`;
    `beal_lm_bose_impl_test (K:beal_series) si Y Q`; `e:I->idx->idx`]
   BEAL_PC_READ_COST_COMAP) THEN
  MP_TAC(ISPECL
   [`K:beal_series`;
    `\i:I. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i))`;
    `\i:I. beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i))`;
    `si:beal_sector`; `Y:I->(idx)group`; `Q:beal_probe`; `e:I->idx->idx`;
    `\(i:I) (x:idx). x`] BEAL_PC_READ_COMAP_READ) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_BOSE_FLOOR_ENVS_ATOM;
               BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
               BEAL_LM_BOSE_IMPL_ISO_ATOM; ETA_AX] THEN
  REWRITE_TAC[beal_lm_bose_impl_test] THEN DISCH_THEN SUBST1_TAC THEN
  SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]);;

(* the number of a code Ixn d                                                *)
let BEAL_BOSE_COORDINATE_IXN = prove
 (`!d. (@n. Ixn n = Ixn d) = d`,
  REWRITE_TAC[TR_BASIC_IDX_INJ; SELECT_REFL]);;

(* the coordinates as a bijection from the carrier of a shape onto the       *)
(* tuples over the codes ixnums (dim S)                                      *)
let BEAL_BOSE_COORDINATE_BIJ = prove
 (`!S (r:(idx)ring).
        BIJ (\z. ixfun (ixnums (beal_prof_shape_dim S))
                   (\j. beal_prof_shape_vec S r z (@n. Ixn n = j)))
            (beal_prof_shape_x S r)
            (ixpi (ixnums (beal_prof_shape_dim S)) (\j. ring_carrier r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_FINITE_IXNUMS;
           BEAL_PROF_SHAPE_VEC_IN_CARRIER; TR_BASIC_IXFUN_EQ] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_FINITE_IXNUMS] THEN
  REWRITE_TAC[ixnums; FORALL_IN_IMAGE; IN_ELIM_THM;
              BEAL_BOSE_COORDINATE_IXN] THEN
  CONJ_TAC THENL
   [SMT_TAC[BEAL_PROF_SHAPE_CODE_VEC; BEAL_PROF_SHAPE_EXT];
    X_GEN_TAC `g:idx->idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_MK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_VEC_CODE) THEN
    EXISTS_TAC
     `beal_prof_shape_code S
        (beal_prof_shape_mk S (r:(idx)ring) (\d. (g:idx->idx) (Ixn d)))` THEN
    ASM_SIMP_TAC[]]);;

(* the tap at the origin lies below a tuple of probes each above its tap at  *)
(* the origin (any series; for BEAL_LM_BOSE_IMPL_LEN_COORD)                  *)
let BEAL_BOSE_COORDINATE_TAP_LE_PI = prove
 (`!(L:beal_series) si J Y Q.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_probe L si (Y j) (Q j)) /\
        (!j. j IN J
             ==> beal_pc_probe_le (beal_pc_probe_tap L si (Y j) (vec 0)) (Q j))
        ==> beal_pc_probe_le
              (beal_pc_probe_tap L si
                 (\i. beal_ix_pi_group J (\j. Y j i)) (vec 0))
              (beal_pc_probe_pi L si J Y Q)`,
  REWRITE_TAC[beal_pc_probe_le] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`W:(A,I)beal_pc_world`; `y:beal_val`] THEN
  DISCH_THEN(LABEL_TAC "h") THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `Y:idx->I->(idx)group`; `Q:idx->beal_probe`] BEAL_PC_PROBE_PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  USE_THEN "h" (fun h -> FIRST_ASSUM(fun pr ->
    MP_TAC(MATCH_MP BEAL_PC_PROBE_NORMAL (CONJ pr h)))) THEN
  ASM_SIMP_TAC[BEAL_IX_PI_GROUP] THEN STRIP_TAC THEN
  (* typed, and placed at the origin in every component *)
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_TAP;
               BEAL_IX_PI_GROUP] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:(A,I)beal_pc_world`; `vec 0:real^2`; `J:idx->bool`;
    `\(j:idx) (i:I). group_carrier ((Y:idx->I->(idx)group) j i)`;
    `y:beal_val`] BEAL_PC_WORLD_AT_IXPI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_ZERO THEN
  EXISTS_TAC
   `\i:I. beal_cone_env_atom si
            (group_carrier ((Y:idx->I->(idx)group) j i))` THEN
  SUBGOAL_THEN `beal_pc_groups ((Y:idx->I->(idx)group) j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_PROBE_GROUPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_tap (L:beal_series) si ((Y:idx->I->(idx)group) j) (vec 0) W
      (\i w. ixapp J ((y:beal_val) i w) j)` MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o
      REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "h" MP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_PI];
    ASM_SIMP_TAC[BEAL_BOSE_FLOOR_TAP_ZERO]]);;

(* a world has the tuple of the scalar queries of the coordinates, indexed   *)
(* by ixnums (dim S), iff it has each of them                                *)
let BEAL_BOSE_COORDINATE_HAS_PI = prove
 (`!p (Lm:beal_lm) W si S c s x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_pc_world (beal_lm_series Lm) W /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
        ==> (beal_pc_world_has W
               (beal_pc_probe_pi (beal_lm_series Lm) si
                  (ixnums (beal_prof_shape_dim S))
                  (\j i. ring_additive_group (beal_lm_r Lm i))
                  (\j. beal_lm_ask Lm si (vec 0) c
                         (&(beal_prof_shape_w S (@n. Ixn n = j)) * s)))
               (\i z. ixfun (ixnums (beal_prof_shape_dim S))
                        (\j. beal_prof_shape_vec S (beal_lm_r Lm i) (x i z)
                               (@n. Ixn n = j))) <=>
             !d. d < beal_prof_shape_dim S
                 ==> beal_pc_world_has W
                       (beal_lm_ask Lm si (vec 0) c
                          (&(beal_prof_shape_w S d) * s))
                       (\i z. beal_prof_shape_vec S (beal_lm_r Lm i)
                                (x i z) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `ixnums (beal_prof_shape_dim S)`;
    `\(j:idx) (i:(B)beal_lm_iota).
        ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\j:idx. beal_lm_ask (Lm:beal_lm) si (vec 0) c
               (&(beal_prof_shape_w S (@n. Ixn n = j)) * s)`;
    `\(i:(B)beal_lm_iota) (z:(B,(B)beal_lm_iota)beal_pc_samples).
        ixfun (ixnums (beal_prof_shape_dim S))
          (\j. beal_prof_shape_vec S (beal_lm_r (Lm:beal_lm) i)
                 ((x:beal_lm_value)
                    i z) (@n. Ixn n = j))`]
   BEAL_PC_WORLD_HAS_PI) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[beal_pc_val; TR_BASIC_IXFUN_IN_IXPI;
                 TR_BASIC_FINITE_IXNUMS; BEAL_PROF_SHAPE_VEC_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_FINITE_IXNUMS] THEN
  REWRITE_TAC[ixnums; FORALL_IN_IMAGE; IN_ELIM_THM;
              BEAL_BOSE_COORDINATE_IXN]);;

let BEAL_LM_BOSE_IMPL_LEN_COORD = prove
 (`!p (Lm:beal_lm) si S c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_len (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) c s))
              (\i. sum {d | d < beal_prof_shape_dim S}
                       (\d. beal_pc_probe_len (beal_lm_series Lm) si
                              (\i. ring_additive_group (beal_lm_r Lm i))
                              (beal_lm_ask Lm si (vec 0) c
                                 (&(beal_prof_shape_w S d) * s)) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK) THEN
  (* the tuple of the asks of the coordinates: a probe, above the tap, and *)
  (* its length                                                            *)
  MAP_EVERY (MP_TAC o ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `ixnums (beal_prof_shape_dim S)`;
    `\(j:idx) (i:(B)beal_lm_iota).
        ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\j:idx. beal_lm_ask (Lm:beal_lm) si (vec 0) c
               (&(beal_prof_shape_w S (@n. Ixn n = j)) * s)`])
   [BEAL_PC_PROBE_LEN_PI; BEAL_BOSE_COORDINATE_TAP_LE_PI; BEAL_PC_PROBE_PI] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_LM_BOSE_IMPL_TAP_LE_ASK;
               REAL_LE_MUL; REAL_POS] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `\i:(B)beal_lm_iota.
        beal_ix_pi_group (ixnums (beal_prof_shape_dim S))
          (\j:idx. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_query (Lm:beal_lm) si S (vec 0) c s`;
    `beal_pc_probe_pi (beal_lm_series (Lm:beal_lm)) si
       (ixnums (beal_prof_shape_dim S))
       (\j i. ring_additive_group (beal_lm_r Lm i))
       (\j. beal_lm_ask Lm si (vec 0) c
              (&(beal_prof_shape_w S (@n. Ixn n = j)) * s))`;
    `\(i:(B)beal_lm_iota) (z:idx).
        ixfun (ixnums (beal_prof_shape_dim S))
          (\j. beal_prof_shape_vec S (beal_lm_r (Lm:beal_lm) i) z
                 (@n. Ixn n = j))`]
   BEAL_LM_BOSE_IMPL_LEN_EQ_OF_EQUIV) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_LM_SERIES_CLAUSES;
               BEAL_PROF_SHAPE_XGROUP; BEAL_IX_PI_GROUP;
               RING_ADDITIVE_GROUP; BEAL_BOSE_COORDINATE_BIJ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TAP_ZERO_LE THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`p:num`; `Lm:beal_lm`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
        `si:beal_sector`; `S:beal_shape`; `c:real^2`; `s:real`;
        `x:beal_lm_value`] BEAL_BOSE_COORDINATE_HAS_PI) THEN
      MP_TAC(ISPECL
       [`p:num`; `Lm:beal_lm`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
        `si:beal_sector`; `S:beal_shape`; `c:real^2`; `s:real`;
        `x:beal_lm_value`] BEAL_LM_BOSE_IMPL_HAS_COORD_ZERO) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. sum (ixnums (beal_prof_shape_dim S))
            (\j. beal_pc_probe_len (beal_lm_series (Lm:beal_lm)) si
                   (\i. ring_additive_group (beal_lm_r Lm i))
                   (beal_lm_ask Lm si (vec 0) c
                      (&(beal_prof_shape_w S (@n. Ixn n = j)) * s)) i)) =
    (\i. sum {d | d < beal_prof_shape_dim S}
             (\d. beal_pc_probe_len (beal_lm_series Lm) si
                    (\i. ring_additive_group (beal_lm_r Lm i))
                    (beal_lm_ask Lm si (vec 0) c
                       (&(beal_prof_shape_w S d) * s)) i))`
  SUBST1_TAC THENL
   [ABS_TAC THEN REWRITE_TAC[ixnums] THEN
    SIMP_TAC[SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF; BEAL_BOSE_COORDINATE_IXN];
    SMT_TAC[BEAL_ASYM_EQ_TRANS]]);;

let BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S a c s) a)
              (beal_pc_probe_len (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) (c - a) s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`; `--a:real^2`] BEAL_LM_BOSE_IMPL_CAP_SHIFT_QUERY) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S (vec 0) (c - a) s`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RINV; GSYM VECTOR_SUB; VECTOR_SUB_REFL;
                  BEAL_LM_SERIES_CLAUSES] THEN
  MESON_TAC[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]);;

let BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_ASK = prove
 (`!p (Lm:beal_lm) si a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si a c s) a)
              (beal_pc_probe_len (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si (vec 0) (c - a) s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real^2`;
    `c:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_QUERY) THEN
  ASM_REWRITE_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask]);;

(* the text of a conjunct of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_CAP_QUERY = prove
 (`!p (Lm:beal_lm) si a c s S.
        beal_lm_local_model p Lm /\
        &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S a c s) a)
              (\i. sum {d | d < beal_prof_shape_dim S}
                       (\d. beal_pc_probe_cap (beal_lm_series Lm) si
                              (\i. ring_additive_group (beal_lm_r Lm i))
                              (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s))
                              a i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_QUERY) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `c - a:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_LEN_COORD) THEN
  MP_TAC(ISPECL
   [`beal_lm_u:((B)beal_lm_iota)net`; `{d | d < beal_prof_shape_dim S}`;
    `\d. beal_pc_probe_cap (beal_lm_series (Lm:beal_lm)) si
           (\i. ring_additive_group (beal_lm_r Lm i))
           (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s)) a`;
    `\d. beal_pc_probe_len (beal_lm_series (Lm:beal_lm)) si
           (\i. ring_additive_group (beal_lm_r Lm i))
           (beal_lm_ask Lm si (vec 0) (c - a)
              (&(beal_prof_shape_w S d) * s))`]
   BEAL_ASYM_EQ_SUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_ASK THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
    SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]]);;

type_invention_error := false;;
