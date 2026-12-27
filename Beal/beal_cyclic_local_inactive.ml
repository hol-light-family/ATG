(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the witness at an inactive    *)
(* prime. The slope of the row of the cover is bounded through the jet       *)
(* Wronskian of its two entries, for one of the two flags with matrix        *)
(* (1 0; 0 1) or (0 1; -1 0).                                                *)
(*                                                                           *)
(*   BEAL_JBOUND_OF_WRONSKIAN        slope estimate from the jet Wronskian   *)
(*   BEAL_CYCLIC_SHAPE_WRONSKIAN     the bound of the jet Wronskian of the   *)
(*                                   two entries of the row                  *)
(*   BEAL_CYCLIC_SHAPE_ROW_DEPTH     an exponent b that bounds both entries  *)
(*                                   of the row and is exact for one of them *)
(*   BEAL_CYCLIC_SHAPE_INACTIVE_AUX  the witness, from the jet of z          *)
(*   BEAL_CYCLIC_SHAPE_WITNESS_INACTIVE                                      *)
(*                                   the witness, from the jet of z pow n    *)
(*                                                                           *)
(* Encoding: as Beal/beal_cyclic_jets.ml. The jets are the maps dd with      *)
(* beal_jet f dd (maps on the algebraic numbers with algebraic values). The  *)
(* two entries of the row are FST and SND of the pair                        *)
(* beal_cyclic_shape_row s w z.                                              *)
(* - x, y, z, w have no typing hypothesis: beal_vexact, beal_vbound,         *)
(*   beal_jexact contain that their element is algebraic, a root w of the    *)
(*   shape is algebraic, and in BEAL_CYCLIC_SHAPE_WITNESS_INACTIVE z is      *)
(*   algebraic because z pow n is (PBEAL_M3_ALG_OF_POW; n is 2 or 3).        *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local_witness.ml (beal_cyclic_shape_witness,     *)
(* BEAL_CYCLIC_SHAPE_CORR_EQ, BEAL_CYCLIC_SHAPE_WITNESS_ZERO,                *)
(* beal_cyclic_shape_bare), and through it the jet calculus and the roots    *)
(* of the shape (Beal/beal_cyclic_local_root.ml: the jets of w and of        *)
(* vel w, the valuation of det w).                                           *)
(* Proofs.                                                                   *)
(* - BEAL_CYCLIC_SHAPE_WRONSKIAN: the two proxies are                        *)
(*   BEAL_CYCLIC_LOCAL_INACTIVE_LOCK; the two error products are brought to  *)
(*   the exponent 2 min 0 t + g one by one (BEAL_VBOUND_MONO, then           *)
(*   BEAL_VBOUND_SUB).                                                       *)
(* - BEAL_CYCLIC_SHAPE_ROW_DEPTH: the exponent b is chosen first with its    *)
(*   four properties, the two upper bounds b <= vd and b <= vd + t are       *)
(*   proved once for both cases.                                             *)
(* - BEAL_CYCLIC_SHAPE_INACTIVE_AUX: the flags are                           *)
(*   beal_cyclic_shape_bare (1,0) (0,1) and                                  *)
(*   beal_cyclic_shape_bare (0,1) (-1,0); their pivot, cross and slope are   *)
(*   computed in BEAL_CYCLIC_LOCAL_INACTIVE_FLAGS.                           *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_local_witness.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* Slope estimate from the jet Wronskian *)
let BEAL_JBOUND_OF_WRONSKIAN = prove
 (`!(p:num) (f:complex->real) (x:complex) (y:complex) (b:real) (d:real).
        beal_pabs p f /\ beal_vexact p f x b /\ beal_vbound p f y b /\
        d <= &0 /\
        (!dd:complex->complex.
              beal_jet f dd
              ==> beal_vbound p f (x * dd y - y * dd x) (&2 * b + d))
        ==> beal_jbound p f (y / x) (&0) d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jbound] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `f:complex->real`; `y:complex`; `x:complex`;
                   `b:real`; `b:real`] BEAL_VBOUND_DIV) THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dd:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_VEXACT_BOUND) THEN
  SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_VEXACT_NE]; ALL_TAC] THEN
  REWRITE_TAC[complex_div] THEN
  MP_TAC(ISPECL
   [`p:num`; `f:complex->real`; `dd:complex->complex`;
    `(y:complex) * inv x`;
    `y * (--(inv x pow 2) * dd x) + inv x * (dd:complex->complex) y`;
    `b + --b`; `d:real`] BEAL_JET_PROXY_DER_IFF) THEN
  ASM_SIMP_TAC[BEAL_JET_PROXY_MUL; BEAL_JET_PROXY; BEAL_JET_PROXY_INV] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `y * (--(inv x pow 2) * dd x) + inv x * (dd:complex->complex) y =
    inv x pow 2 * (x * dd y - y * dd x)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(x = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `d = &2 * --b + (&2 * b + d)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_VBOUND_MUL THEN ASM_SMT_TAC[BEAL_VEXACT_BOUND;
    BEAL_VEXACT_POW; BEAL_VEXACT_INV]);;

(* A jet bound gives the proxy 0 at the depth of the derivative              *)
let BEAL_CYCLIC_LOCAL_INACTIVE_LOCK = prove
 (`!(p:num) (f:complex->real) (dd:complex->complex) (x:complex) (a:real)
    (c:real).
        beal_pabs p f /\ beal_jet f dd /\ beal_jbound p f x a c
        ==> beal_jet_proxy p f dd x (Cx(&0)) c`,
  ASM_SMT_TAC[beal_jet_proxy; COMPLEX_SUB_RZERO; BEAL_JBOUND_DER_VAL;
    beal_jbound]);;

let BEAL_CYCLIC_SHAPE_WRONSKIAN = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (z:complex)
    (t:real) (dl:real) (g:real) (dd:complex->complex).
        beal_pabs p f /\ beal_cyclic_shape_root s w /\
        beal_jexact p f z t (t - dl) /\
        g <= --(beal_cyclic_shape_vd s p) /\
        g <= beal_cyclic_shape_vd s p - dl + abs t /\
        beal_jet f dd
        ==> beal_vbound p f
              (FST(beal_cyclic_shape_row s w z) *
               dd(SND(beal_cyclic_shape_row s w z)) -
               SND(beal_cyclic_shape_row s w z) *
               dd(FST(beal_cyclic_shape_row s w z)))
              (&2 * min (&0) t + g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CYCLIC_SHAPE_ROW_ZERO; BEAL_CYCLIC_SHAPE_ROW_ONE] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_JET) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_JET_VEL) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_VAL_DET) THEN
  ASM_REWRITE_TAC[beal_cyclic_shape_det] THEN
  ABBREV_TAC `v = beal_cyclic_shape_vel s w` THEN
  ABBREV_TAC `vd = beal_cyclic_shape_vd s p` THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `beal_jexact p f z t (t - dl)` THEN
  REWRITE_TAC[beal_jexact] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `dd:complex->complex`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_jet_proxy p f dd w (Cx(&0)) (--vd) /\
    beal_jet_proxy p f dd v (Cx(&0)) (--vd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_LOCAL_INACTIVE_LOCK; BEAL_JEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jet_proxy p f dd z (dd z) (min (&0) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JET_PROXY_MONO THEN EXISTS_TAC `t:real` THEN
    ASM_SMT_TAC[BEAL_JET_PROXY; BEAL_VEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jet_proxy p f dd (Cx(&1) - z) (Cx(&0) - dd z) (min (&0) t)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[beal_jet_proxy]) THENL
   [MATCH_MP_TAC BEAL_JET_PROXY_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_MONO THEN ASM_SMT_TAC[BEAL_JET_PROXY_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jet_proxy p f dd (w + v * z)
      (Cx(&0) + (v * dd z + z * Cx(&0))) (--vd + min (&0) t)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[beal_jet_proxy]) THENL
   [MATCH_MP_TAC BEAL_JET_PROXY_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JET_PROXY_MONO THEN ASM_SMT_TAC[];
      MATCH_MP_TAC BEAL_JET_PROXY_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&1) - z) * dd(w + v * z) - (w + v * z) * dd(Cx(&1) - z) =
    ((Cx(&1) - z) *
     (dd(w + v * z) - (Cx(&0) + (v * dd z + z * Cx(&0)))) -
     (w + v * z) * (dd(Cx(&1) - z) - (Cx(&0) - dd z))) +
    (w + v) * (dd:complex->complex) z`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_VBOUND_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_VBOUND_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_VBOUND_MONO THENL
     [EXISTS_TAC `min (&0) t + (--vd + min (&0) t)`;
      EXISTS_TAC `(--vd + min (&0) t) + min (&0) t`] THEN
    ASM_SMT_TAC[BEAL_VBOUND_MUL];
    MATCH_MP_TAC BEAL_VBOUND_MONO THEN
    EXISTS_TAC `(vd:real) + (t - dl)` THEN
    ASM_SMT_TAC[BEAL_VBOUND_MUL; BEAL_VEXACT_BOUND]]);;

let BEAL_CYCLIC_SHAPE_ROW_DEPTH = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (z:complex)
    (t:real).
        beal_pabs p f /\ beal_cyclic_shape_root s w /\
        beal_vexact p f z t /\
        ~(z pow (beal_cyclic_shape_n s) = Cx(&1))
        ==> ?b:real.
                min (&0) t <= b /\
                b - min (&0) t <= beal_cyclic_shape_vd s p /\
                beal_vbound p f (FST(beal_cyclic_shape_row s w z)) b /\
                beal_vbound p f (SND(beal_cyclic_shape_row s w z)) b /\
                (beal_vexact p f (FST(beal_cyclic_shape_row s w z)) b \/
                 beal_vexact p f (SND(beal_cyclic_shape_row s w z)) b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CYCLIC_SHAPE_ROW_ZERO; BEAL_CYCLIC_SHAPE_ROW_ONE] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_JET_VEL) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROOT_VAL_DET) THEN
  ASM_REWRITE_TAC[beal_cyclic_shape_det; beal_jbound] THEN
  ABBREV_TAC `v = beal_cyclic_shape_vel s w` THEN
  ABBREV_TAC `vd = beal_cyclic_shape_vd s p` THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_VEXACT_BOUND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_VEXACT_BOUND o
    check (fun th -> rand(rator(concl th)) = `z:complex`)) THEN
  SUBGOAL_THEN `beal_vbound p f (Cx(&1) - z) (min (&0) t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_VBOUND_SUB_MIN; BEAL_VEXACT_ONE; BEAL_VEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vbound p f (w + v * z) (min (&0) t)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_VBOUND_ADD_MIN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `t = &0 + t` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&1) - z IN ring_carrier algebraic_numbers /\
    w + v * z IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VBOUND_ALG]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) - z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(z pow beal_cyclic_shape_n s = Cx(&1))` THEN
    SUBGOAL_THEN `z = Cx(&1)` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. min (&0) t <= b /\
        beal_vbound p f (Cx(&1) - z) b /\
        beal_vbound p f (w + v * z) b /\
        (beal_vexact p f (Cx(&1) - z) b \/ beal_vexact p f (w + v * z) b)`
  (X_CHOOSE_THEN `b:real` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   [DISJ_CASES_TAC(SPECL [`(f:complex->real)(w + v * z)`;
                          `(f:complex->real)(Cx(&1) - z)`]
      REAL_LE_TOTAL) THENL
     [ASM_SMT_TAC[BEAL_VEXACT_EXISTS; BEAL_VEXACT_BOUND;
       BEAL_VEXACT_BOUND_IFF; BEAL_VBOUND_OF_NORM_LE];
      SUBGOAL_THEN `~(w + v * z = Cx(&0))` ASSUME_TAC THENL
       [DISCH_TAC THEN BEAL_JETS_TAC THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[BEAL_VEXACT_EXISTS; BEAL_VEXACT_BOUND;
        BEAL_VEXACT_BOUND_IFF; BEAL_VBOUND_OF_NORM_LE]];
    ALL_TAC] THEN
  EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:real) <= vd /\ b <= vd + t` MP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_VEXACT_BOUND_IFF] THEN
    SUBGOAL_THEN `(w:complex) + v = (w + v * z) + v * (Cx(&1) - z)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_ADD THEN
    ASM_SMT_TAC[BEAL_VBOUND_MUL];
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `(w:complex) + v`;
                  `z:complex`; `vd:real`; `t:real`] BEAL_VEXACT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_VEXACT_BOUND_IFF] THEN
    SUBGOAL_THEN `((w:complex) + v) * z = (w + v * z) - w * (Cx(&1) - z)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_SUB THEN
    ASM_SMT_TAC[BEAL_VBOUND_MUL]]);;

(* Pivot, cross and slope of the two bare flags (1 0; 0 1) and (0 1; -1 0)  *)
(* (rows alpha, beta)                                                        *)
let BEAL_CYCLIC_LOCAL_INACTIVE_FLAGS = prove
 (`(!y:complex#complex.
        beal_spectral_flag_pivot
          (beal_cyclic_shape_bare (&1:int,&0:int) (&0:int,&1:int)) y =
        FST y /\
        beal_spectral_flag_cross
          (beal_cyclic_shape_bare (&1:int,&0:int) (&0:int,&1:int)) y =
        SND y /\
        beal_spectral_flag_slope
          (beal_cyclic_shape_bare (&1:int,&0:int) (&0:int,&1:int)) y =
        SND y / FST y) /\
   (!y:complex#complex.
        beal_spectral_flag_pivot
          (beal_cyclic_shape_bare (&0:int,&1:int) (-- &1:int,&0:int)) y =
        SND y /\
        beal_spectral_flag_cross
          (beal_cyclic_shape_bare (&0:int,&1:int) (-- &1:int,&0:int)) y =
        --(FST y) /\
        beal_spectral_flag_slope
          (beal_cyclic_shape_bare (&0:int,&1:int) (-- &1:int,&0:int)) y =
        --(FST y) / SND y)`,
  MP_TAC(ISPECL [`(&1:int,&0:int)`; `(&0:int,&1:int)`]
    BEAL_CYCLIC_SHAPE_BARE) THEN
  MP_TAC(ISPECL [`(&0:int,&1:int)`; `(-- &1:int,&0:int)`]
    BEAL_CYCLIC_SHAPE_BARE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[beal_spectral_flag_slope; beal_spectral_flag_pivot;
    beal_spectral_flag_cross; int_of_num_th; int_neg_th; CX_NEG] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_RID; COMPLEX_MUL_LZERO;
    COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_MUL_RNEG;
    COMPLEX_SUB_RNEG; COMPLEX_ADD_LID; COMPLEX_NEG_NEG]);;

let BEAL_CYCLIC_SHAPE_INACTIVE_AUX = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (q:real) (w:complex)
    (z:complex) (t:real) (dl:real) (g:real).
        beal_pabs p f /\ &1 < q /\ beal_cyclic_shape_root s w /\
        beal_jexact p f z t (t - dl) /\
        ~(z pow (beal_cyclic_shape_n s) = Cx(&1)) /\
        g <= --(beal_cyclic_shape_vd s p) /\
        g <= beal_cyclic_shape_vd s p - dl + abs t
        ==> beal_cyclic_shape_witness s p f q w z g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_vexact p f z t` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_jexact p f z t (t - dl)` THEN SIMP_TAC[beal_jexact];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ROW_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_VD_NONNEG) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `g - &2 * (b - min (&0) t) <= &0` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `w IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!dd. beal_jet f dd
         ==> beal_vbound p f
              (FST(beal_cyclic_shape_row s w z) *
               dd(SND(beal_cyclic_shape_row s w z)) -
               SND(beal_cyclic_shape_row s w z) *
               dd(FST(beal_cyclic_shape_row s w z)))
              (&2 * b + (g - &2 * (b - min (&0) t)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `&2 * b + (g - &2 * (b - min (&0) t)) = &2 * min (&0) t + g`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_WRONSKIAN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
  MATCH_MP_TAC BEAL_CYCLIC_SHAPE_WITNESS_ZERO THENL
   [MAP_EVERY EXISTS_TAC
     [`b - min (&0) t`;
      `beal_cyclic_shape_bare (&1:int,&0:int) (&0:int,&1:int)`] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_LOCAL_INACTIVE_FLAGS; BEAL_CYCLIC_SHAPE_CORR_EQ;
      BEAL_VEXACT_NE; BEAL_JBOUND_OF_WRONSKIAN];
    MAP_EVERY EXISTS_TAC
     [`b - min (&0) t`;
      `beal_cyclic_shape_bare (&0:int,&1:int) (-- &1:int,&0:int)`] THEN
    ASM_REWRITE_TAC[BEAL_CYCLIC_LOCAL_INACTIVE_FLAGS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_CORR_EQ; BEAL_CYCLIC_LOCAL_INACTIVE_FLAGS;
        BEAL_VBOUND_NEG];
      ASM_SMT_TAC[BEAL_VEXACT_NE];
      REWRITE_TAC[complex_div; COMPLEX_MUL_LNEG] THEN
      REWRITE_TAC[GSYM complex_div] THEN
      MATCH_MP_TAC BEAL_JBOUND_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BEAL_JBOUND_OF_WRONSKIAN THEN EXISTS_TAC `b:real` THEN
      ASM_SMT_TAC[BEAL_VBOUND_NEG; COMPLEX_NEG_SUB]]]);;

let BEAL_CYCLIC_SHAPE_WITNESS_INACTIVE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (q:real) (w:complex)
    (z:complex) (m:real) (dl:real) (g:real).
        beal_pabs p f /\ &1 < q /\ beal_cyclic_shape_root s w /\
        ~(z pow (beal_cyclic_shape_n s) = Cx(&1)) /\
        beal_jexact p f (z pow (beal_cyclic_shape_n s)) m (m - dl) /\
        g <= min (--(beal_cyclic_shape_vd s p))
                 (beal_cyclic_shape_vd s p - beal_cyclic_shape_wild s p -
                  dl + abs m / &(beal_cyclic_shape_n s))
        ==> beal_cyclic_shape_witness s p f q w z g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CYCLIC_SHAPE_INACTIVE_AUX THEN
  MAP_EVERY EXISTS_TAC
   [`m / &(beal_cyclic_shape_n s)`; `dl + beal_cyclic_shape_wild s p`] THEN
  ASM_REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `f:complex->real`; `z:complex`; `m:real`;
                   `beal_cyclic_shape_wild s p`; `dl:real`;
                   `beal_cyclic_shape_n s`] BEAL_JEXACT_OF_POW) THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_VAL_N;
      REAL_ARITH `(t:real) - dl - w = t - (dl + w)`];
    ASM_REAL_ARITH_TAC]);;

type_invention_error := false;;
