(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the local bound for physical        *)
(* coordinates.                                                              *)
(*                                                                           *)
(* Theorems, for a valuation subring V of the reals:                         *)
(*   BEAL_KLEIN_GEO_PHYSICAL_INT, _PHYSICAL_SMALL   where 7 is a unit,       *)
(*       integral (small) data gives integral (small) coordinates;           *)
(*   BEAL_KLEIN_GEO_DET_INT, _DET_SMALL   the determinant of three integral  *)
(*       vectors is integral, and small if the first vector is small;        *)
(*   BEAL_KLEIN_GEO_DET_BAD   where 7 is small, 7 times the determinant of   *)
(*       three vectors with integral data is small.                          *)
(* The steps: beal_klein_geo_root with BEAL_KLEIN_GEO_ROOT_CUBE, _ROOT_NE;   *)
(* BEAL_KLEIN_GEO_CHART_IMPOSSIBLE, _NORMALIZED, _CONTROL_LE, _CONTROL_LT,   *)
(* _UNIT_ROOT, _AT_BAD, _DET_ZERO.                                           *)
(*                                                                           *)
(* The argument. Let P^3 = 7. Integral data (K,h,T) implies integrality of P *)
(* times the coordinates. Indeed otherwise, taking a rescaled vector, we can *)
(* assume the coordinates integral and primitive, with the data, after       *)
(* scaling the vector by 1/P, reducing to zero. Thus the data itself reduces *)
(* to zero, forcing unit coordinates. Normalize the first to one and use the *)
(* chart. Then E and both Hbar and Sbar have to be small; impossible by      *)
(* Bezout. This works at all valuations: P is a unit or small.               *)
(*                                                                           *)
(* The statements.                                                           *)
(* - The valuation subrings are written as in                                *)
(*   Beal/beal_klein_geometry_val.ml.                                        *)
(* - The control of P times the coordinates by the data is stated at the     *)
(*   level 1: BEAL_KLEIN_GEO_CONTROL_LE and BEAL_KLEIN_GEO_CONTROL_LT.       *)
(* - If 7 is a unit then P is a unit (BEAL_KLEIN_GEO_UNIT_ROOT); with        *)
(*   BEAL_KLEIN_GEO_SIZE_SCALE_UNIT it gives that beal_klein_geo_size_le     *)
(*   and beal_klein_geo_size_lt hold for P x if and only if they hold for x. *)
(* - BEAL_KLEIN_GEO_AT_BAD and BEAL_KLEIN_GEO_DET_ZERO speak of the residue  *)
(*   field of characteristic 7; they are stated modulo the maximal ideal.    *)
(* - The cube root of 7 is &7 rpow inv(&3).                                  *)
(*                                                                           *)
(* The proofs use the tactics of Beal/beal_klein_geometry_val.ml for the     *)
(* computations modulo the maximal ideal. For BEAL_KLEIN_GEO_CONTROL_LE the  *)
(* vector is normalized by the inverse of an entry that divides the others   *)
(* (BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_DOMINANT, _PRIMITIVE).                   *)
(* Inputs: Beal/beal_klein_geometry_val.ml,                                  *)
(* Beal/beal_klein_geometry_chart.ml, Beal/beal_klein_geometry_fibre.ml.     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "ANT/valuation_ring.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_geometry_val.ml";;

prioritize_num();;
prioritize_real();;

(* The real cube root of 7.                                                  *)

let beal_klein_geo_root = new_definition
 `beal_klein_geo_root = &7 rpow inv(&3)`;;

let BEAL_KLEIN_GEO_ROOT_CUBE = prove
 (`beal_klein_geo_root pow 3 = &7`,
  ASM_SMT_TAC[beal_klein_geo_root; RPOW_POW; RPOW_RPOW]);;

let BEAL_KLEIN_GEO_ROOT_NE = prove
 (`~(beal_klein_geo_root = &0)`,
  ASM_SMT_TAC[beal_klein_geo_root; RPOW_POS_LT]);;

let BEAL_KLEIN_GEO_CHART_IMPOSSIBLE = prove
 (`!V b z.
        valuation_subring real_ring V /\ beal_klein_geo_unit V b /\
          beal_klein_geo_unit V z /\
        beal_klein_geo_size_lt V
         (beal_klein_geo_data (beal_klein_vec_scale (inv beal_klein_geo_root)
           (&1,b * z pow 3,z)))
        ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_KLEIN_GEO_DATA_SCALE; beal_klein_geo_size_lt] THEN
  MP_TAC BEAL_KLEIN_GEO_ROOT_CUBE THEN MP_TAC BEAL_KLEIN_GEO_ROOT_NE THEN
  SPEC_TAC(`beal_klein_geo_root`,`P:real`) THEN GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP BEAL_KLEIN_GEOMETRY_VAL_UNIT_IN)
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[beal_klein_geo_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `q = inv P` THEN
  SUBGOAL_THEN `P * q = &1` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[REAL_MUL_RINV]; ALL_TAC] THEN
  (* 1 + b + b^3 z^7 = P^4 E and b = 2 + P^2 r.                              *)
  ABBREV_TAC `E = (&1 + b + b pow 3 * z pow 7) * q pow 4` THEN
  ABBREV_TAC `r = (b - &2) * q pow 2` THEN
  SUBGOAL_THEN
   `&2 + P pow 2 * r = b /\ P pow 4 * E = &1 + b + b pow 3 * z pow 7`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r"; "E"] THEN
    UNDISCH_TAC `P * q = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_RES_BEZOUT THEN
  MAP_EVERY EXISTS_TAC [`V:real->bool`; `P:real`; `E:real`; `r:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `E = k pow 3 * (q pow 4 * beal_klein_phys_bigk (&1,b * z pow 3,z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[BEAL_KLEIN_GEO_K_CHART] THEN EXPAND_TAC "E" THEN
      UNDISCH_TAC `z * k = &1` THEN CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    SUBGOAL_THEN
     `beal_klein_geo_hbar P r E =
      --(k * b pow 2) * (q pow 6 * beal_klein_phys_h (&1,b * z pow 3,z))`
    SUBST1_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_H_RESCALE) THEN
      MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_H_CHART) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `z * k = &1` THEN UNDISCH_TAC `P * q = &1` THEN
      CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    SUBGOAL_THEN
     `beal_klein_geo_sbar P r E =
      b pow 6 * (q pow 14 * beal_klein_phys_bigt (&1,b * z pow 3,z))`
    SUBST1_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_S_RESCALE) THEN
      MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_T_CHART) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `P * q = &1` THEN
      CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC]]);;

let BEAL_KLEIN_GEO_NORMALIZED = prove
 (`!V v. valuation_subring real_ring V /\
         beal_klein_geo_size_le V v /\ ~(beal_klein_geo_size_lt V v) /\
         beal_klein_geo_size_lt V (beal_klein_geo_data (beal_klein_vec_scale
           (inv beal_klein_geo_root) v))
         ==> F`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:real->bool`; `x:real`; `y:real`; `z:real`] THEN
  STRIP_TAC THEN
  (* By BEAL_KLEIN_GEO_SIZE_DATA_SCALE_LT at the cube root of 7: the data    *)
  (* of (x,y,z) are small.                                                   *)
  SUBGOAL_THEN `beal_klein_geo_size_lt V (beal_klein_geo_data (x,y,z))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`V:real->bool`; `beal_klein_geo_root`;
      `beal_klein_vec_scale (inv beal_klein_geo_root) (x,y,z)`]
     BEAL_KLEIN_GEO_SIZE_DATA_SCALE_LT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_KLEIN_GEO_VAL_P; BEAL_KLEIN_GEO_ROOT_CUBE];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[beal_klein_vec_scale; PAIR_EQ] THEN
    MP_TAC BEAL_KLEIN_GEO_ROOT_NE THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_UNIT_COORDS) THEN
  ASM_REWRITE_TAC[beal_klein_geo_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)))) THEN
  (* The chart: w = z/x with inverse j, b = (y/x)/w^3 with inverse c.        *)
  ABBREV_TAC `w = i * z:real` THEN ABBREV_TAC `j = x * k:real` THEN
  ABBREV_TAC `b = i * y * j pow 3` THEN
  ABBREV_TAC `c = x * l * w pow 3` THEN
  SUBGOAL_THEN
   `(w:real) IN V /\ (j:real) IN V /\ (b:real) IN V /\ (c:real) IN V`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "b"; "j"; "w"] THEN
    REPEAT CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w * j = &1 /\ b * c = &1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "b"; "j"; "w"] THEN
    MAP_EVERY UNDISCH_TAC [`x * i = &1`; `y * l = &1`; `z * k = &1`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_CHART_IMPOSSIBLE THEN
  MAP_EVERY EXISTS_TAC [`V:real->bool`; `b:real`; `w:real`] THEN
  ASM_REWRITE_TAC[beal_klein_geo_unit] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `j:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_klein_vec_scale (inv beal_klein_geo_root) (&1,b * w pow 3,w) =
    beal_klein_vec_scale i
     (beal_klein_vec_scale (inv beal_klein_geo_root) (x,y,z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_klein_vec_scale; PAIR_EQ] THEN EXPAND_TAC "b" THEN
    MAP_EVERY UNDISCH_TAC
     [`i * z:real = w`; `x * i = &1`; `w * j = &1`] THEN
    CONV_TAC REAL_RING;
    MATCH_MP_TAC BEAL_KLEIN_GEO_SIZE_DATA_SCALE_LT THEN ASM_REWRITE_TAC[]]);;

(* Of two reals one divides the other in V; so a vector that is not in V^3   *)
(* becomes primitive (in V^3, not all entries small) after scaling by a      *)
(* small s, the inverse of an entry that divides the others.                 *)

let BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_DOMINANT = prove
 (`!V a b. valuation_subring real_ring V
           ==> ?t a' b'. (t = a \/ t = b) /\ a' IN V /\ b' IN V /\
                         a = t * a' /\ b = t * b'`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = &0` THENL
   [MAP_EVERY EXISTS_TAC [`b:real`; `&0`; `&1`] THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `b = &0` THENL
   [MAP_EVERY EXISTS_TAC [`a:real`; `&1`; `&0`] THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`V:real->bool`; `b * inv a`]
    BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0; REAL_INV_MUL; REAL_INV_INV] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:real`; `&1`; `b * inv a`];
    MAP_EVERY EXISTS_TAC [`b:real`; `inv b * a`; `&1`]] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN
  UNDISCH_TAC `~(a = &0)` THEN UNDISCH_TAC `~(b = &0)` THEN
  CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_PRIMITIVE = prove
 (`!V a b c.
        valuation_subring real_ring V /\ ~(a IN V /\ b IN V /\ c IN V)
        ==> ?s. beal_klein_geo_small V s /\
                beal_klein_geo_size_le V (s * a,s * b,s * c) /\
                ~(beal_klein_geo_size_lt V (s * a,s * b,s * c))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_DOMINANT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `a1:real`; `b1:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`V:real->bool`; `u:real`; `c:real`]
    BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_DOMINANT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `u1:real`; `c1:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  (* Everything in terms of t (the entry that divides the others), u1, a1,   *)
  (* b1, c1.                                                                 *)
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun tm -> UNDISCH_THEN tm (K ALL_TAC))
   [`a = u * a1`; `b = u * b1`; `u = t * u1`; `c = t * c1`] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((t:real) IN V)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]; ALL_TAC] THEN
  EXISTS_TAC `inv t` THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_SMALL_ALT; REAL_INV_INV] THEN
  SUBGOAL_THEN
   `inv t * (t * u1) * a1 = u1 * a1 /\ inv t * (t * u1) * b1 = u1 * b1 /\
    inv t * t * c1 = c1`
   (fun th -> REWRITE_TAC[th])
  THENL [UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_klein_geo_size_le; beal_klein_geo_size_lt;
    BEAL_KLEIN_GEOMETRY_VAL_IN_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `c1 = &1 \/ u1 = &1 /\ (a1 = &1 \/ b1 = &1)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`t = t * u1 \/ t = t * c1`;
      `t * u1 = (t * u1) * a1 \/ t * u1 = (t * u1) * b1`; `~(t = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_VAL_NOT_SMALL_1]);;

let BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_SIZE_LT_LE = prove
 (`!V v. beal_klein_geo_size_lt V v ==> beal_klein_geo_size_le V v`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_klein_geo_size_lt; beal_klein_geo_size_le;
    BEAL_KLEIN_GEOMETRY_VAL_SMALL_IN]);;

(* At every valuation, integral data gives integrality of the cube root of 7 *)
(* times the coordinates, and small data gives smallness.                    *)

let BEAL_KLEIN_GEO_CONTROL_LE = prove
 (`!V v. valuation_subring real_ring V /\ beal_klein_geo_size_le V
   (beal_klein_geo_data v)
         ==> beal_klein_geo_size_le V (beal_klein_vec_scale
           beal_klein_geo_root v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:real->bool`; `x:real`; `y:real`; `z:real`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_klein_vec_scale; beal_klein_geo_size_le] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`V:real->bool`; `beal_klein_geo_root * x`; `beal_klein_geo_root * y`;
    `beal_klein_geo_root * z`]
   BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_NORMALIZED THEN
  MAP_EVERY EXISTS_TAC
   [`V:real->bool`;
    `(s * beal_klein_geo_root * x,s * beal_klein_geo_root * y,
      s * beal_klein_geo_root * z)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_klein_vec_scale (inv beal_klein_geo_root)
     (s * beal_klein_geo_root * x,s * beal_klein_geo_root * y,
      s * beal_klein_geo_root * z) =
    beal_klein_vec_scale s (x,y,z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_klein_vec_scale; PAIR_EQ] THEN
    MP_TAC BEAL_KLEIN_GEO_ROOT_NE THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[BEAL_KLEIN_GEO_SIZE_DATA_SCALE_SMALL]]);;

let BEAL_KLEIN_GEO_CONTROL_LT = prove
 (`!V v. valuation_subring real_ring V /\ beal_klein_geo_size_lt V
   (beal_klein_geo_data v)
         ==> beal_klein_geo_size_lt V (beal_klein_vec_scale
           beal_klein_geo_root v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:real->bool`; `x:real`; `y:real`; `z:real`] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_NORMALIZED THEN
  MAP_EVERY EXISTS_TAC
   [`V:real->bool`; `beal_klein_vec_scale beal_klein_geo_root (x,y,z)`] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_CONTROL_LE;
    BEAL_KLEIN_GEOMETRY_LOCAL_BOUND_SIZE_LT_LE] THEN
  SUBGOAL_THEN
   `beal_klein_vec_scale (inv beal_klein_geo_root)
     (beal_klein_vec_scale beal_klein_geo_root (x,y,z)) = (x,y,z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_klein_vec_scale; PAIR_EQ] THEN
    MP_TAC BEAL_KLEIN_GEO_ROOT_NE THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[]]);;

let BEAL_KLEIN_GEO_UNIT_ROOT = prove
 (`!V. valuation_subring real_ring V /\ beal_klein_geo_unit V (&7)
       ==> beal_klein_geo_unit V beal_klein_geo_root`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_UNIT_EQ; BEAL_KLEIN_GEO_VAL_P;
    BEAL_KLEIN_GEO_ROOT_CUBE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`V:real->bool`; `&7`]
    BEAL_KLEIN_GEOMETRY_VAL_UNIT_NOT_SMALL) THEN
  ASM_REWRITE_TAC[GSYM BEAL_KLEIN_GEO_ROOT_CUBE] THEN
  BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;

let BEAL_KLEIN_GEO_PHYSICAL_INT = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_unit V (&7) /\
         beal_klein_geo_size_le V (beal_klein_geo_data x)
         ==> beal_klein_geo_size_le V x`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_CONTROL_LE; BEAL_KLEIN_GEO_SIZE_SCALE_UNIT;
    BEAL_KLEIN_GEO_UNIT_ROOT]);;

let BEAL_KLEIN_GEO_PHYSICAL_SMALL = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_unit V (&7) /\
         beal_klein_geo_size_lt V (beal_klein_geo_data x)
         ==> beal_klein_geo_size_lt V x`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_CONTROL_LT; BEAL_KLEIN_GEO_SIZE_SCALE_UNIT;
    BEAL_KLEIN_GEO_UNIT_ROOT]);;

let BEAL_KLEIN_GEO_DET_INT = prove
 (`!V a b c.
        valuation_subring real_ring V /\
        beal_klein_geo_size_le V a /\ beal_klein_geo_size_le V b /\
          beal_klein_geo_size_le V c
        ==> beal_klein_mat_det (a,b,c) IN V`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_size_le; beal_klein_mat_det;
              beal_klein_vec_dot; beal_klein_vec_cross] THEN
  REPEAT STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC);;

let BEAL_KLEIN_GEO_DET_SMALL = prove
 (`!V a b c.
        valuation_subring real_ring V /\
        beal_klein_geo_size_lt V a /\ beal_klein_geo_size_le V b /\
          beal_klein_geo_size_le V c
        ==> beal_klein_geo_small V (beal_klein_mat_det (a,b,c))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_size_le; beal_klein_geo_size_lt;
              beal_klein_mat_det; beal_klein_vec_dot;
              beal_klein_vec_cross] THEN
  REPEAT STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;

(* At 7, integral data implies that the vector scaled by the cube root of 7  *)
(* is integral and that all three polynomials vanish at it modulo the        *)
(* maximal ideal.                                                            *)

let BEAL_KLEIN_GEO_AT_BAD = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_small V (&7) /\
         beal_klein_geo_size_le V (beal_klein_geo_data x)
         ==> beal_klein_geo_size_le V (beal_klein_vec_scale
           beal_klein_geo_root x) /\
             beal_klein_geo_size_lt V (beal_klein_geo_data
               (beal_klein_vec_scale beal_klein_geo_root x))`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_CONTROL_LE; BEAL_KLEIN_GEO_SIZE_DATA_SCALE_SMALL;
    BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW; BEAL_KLEIN_GEO_ROOT_CUBE;
    BEAL_KLEIN_GEO_VAL_P]);;

(* When 7 is small, three common zeros of K, h, T modulo the maximal ideal   *)
(* have a small determinant (they lie on the plane z = 4 x).                 *)

let BEAL_KLEIN_GEO_DET_ZERO = prove
 (`!V a b c.
        valuation_subring real_ring V /\ beal_klein_geo_small V (&7) /\
        beal_klein_geo_size_le V a /\ beal_klein_geo_size_le V b /\
          beal_klein_geo_size_le V c /\
        beal_klein_geo_size_lt V (beal_klein_geo_data a) /\
          beal_klein_geo_size_lt V (beal_klein_geo_data b) /\
        beal_klein_geo_size_lt V (beal_klein_geo_data c)
        ==> beal_klein_geo_small V (beal_klein_mat_det (a,b,c))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_size_le] THEN
  MAP_EVERY X_GEN_TAC
   [`V:real->bool`; `a1:real`; `a2:real`; `a3:real`; `b1:real`; `b2:real`;
    `b3:real`; `c1:real`; `c2:real`; `c3:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`V:real->bool`; `a1:real`; `a2:real`; `a3:real`]
    BEAL_KLEIN_GEO_LINE) THEN
  MP_TAC(SPECL [`V:real->bool`; `b1:real`; `b2:real`; `b3:real`]
    BEAL_KLEIN_GEO_LINE) THEN
  MP_TAC(SPECL [`V:real->bool`; `c1:real`; `c2:real`; `c3:real`]
    BEAL_KLEIN_GEO_LINE) THEN
  ASM_REWRITE_TAC[beal_klein_geo_size_le] THEN REPEAT DISCH_TAC THEN
  (* The third coordinates are 4 times the first ones modulo the maximal     *)
  (* ideal.                                                                  *)
  SUBGOAL_THEN
   `beal_klein_geometry_val_cong V a3 (&4 * a1) /\
    beal_klein_geometry_val_cong V b3 (&4 * b1) /\
    beal_klein_geometry_val_cong V c3 (&4 * c1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_klein_geometry_val_cong] THEN
    REPEAT CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[beal_klein_mat_det; beal_klein_vec_dot;
              beal_klein_vec_cross] THEN
  BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;

let BEAL_KLEIN_GEO_DET_BAD = prove
 (`!V a b c.
        valuation_subring real_ring V /\ beal_klein_geo_small V (&7) /\
        beal_klein_geo_size_le V (beal_klein_geo_data a) /\
          beal_klein_geo_size_le V (beal_klein_geo_data b) /\
        beal_klein_geo_size_le V (beal_klein_geo_data c)
        ==> beal_klein_geo_small V (&7 * beal_klein_mat_det (a,b,c))`,
  ASM_SMT_TAC[beal_klein_mat_scale; BEAL_KLEIN_MAT_DET_SCALE;
    BEAL_KLEIN_GEO_ROOT_CUBE; BEAL_KLEIN_GEO_DET_ZERO;
      BEAL_KLEIN_GEO_AT_BAD]);;
