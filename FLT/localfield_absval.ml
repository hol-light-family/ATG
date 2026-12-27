(* ========================================================================= *)
(* Local fields, absolute values on finite extensions of a complete          *)
(* discretely valued field and on algebraic extensions of Q_p. Let r be a    *)
(* complete DVR with fraction field K = fraction_ring r and absolute value f *)
(* = c zpow --v_m on K (c > 1), and l a field extension of K with a basis of *)
(* n elements, n nonzero in K (the hypotheses of                             *)
(* COMPLETE_DVR_INTEGRAL_CLOSURE of FLT/dvrextension.ml). Then f extends to  *)
(* exactly one nonarchimedean absolute value g on l, and the unit ball of g  *)
(* is the integral closure of r in l                                         *)
(* (COMPLETE_DVR_ABSOLUTE_VALUE_EXTENSION). Section 1: an absolute value     *)
(* whose unit ball is a DVR is determined by its value at one element of     *)
(* positive valuation (DVR_ABSOLUTE_VALUE_UNIQUE). Section 2: the unit ball  *)
(* of a nonarchimedean absolute value is a valuation subring                 *)
(* (NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING), and the only valuation      *)
(* subrings of the fraction field containing a DVR are the DVR and the field *)
(* (DVR_VALUATION_SUBRING_OVERRING). Section 3: the integral closure has     *)
(* fraction field l (INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS), and for an        *)
(* integral extension of DVRs v_M = e v_m on the base field                  *)
(* (DVR_INTEGRAL_EXTENSION_RAMIFICATION). Section 4: the extension is        *)
(* g x = (c rpow inv(&e)) zpow --v_M(x), with rpow from                      *)
(* Multivariate/transcendentals.ml. Section 5: when K has characteristic 0   *)
(* the same holds for any algebraic extension l of K                         *)
(* (COMPLETE_DVR_ABSOLUTE_VALUE_ALGEBRAIC_EXTENSION), and for r = Z_p        *)
(* (PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) for any algebraic closure of   *)
(* Q_p with its absolute value.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 14 theorems of this file are kept.  *)

needs "FLT/dvrextension.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "FLT/localfield.ml";;
needs "FLT/localfield_topology.ml";;
needs "Multivariate/transcendentals.ml";;

(* ------------------------------------------------------------------------- *)
(* Absolute values with a DVR as unit ball. Let r be a DVR with fraction     *)
(* field k along h, and f an absolute value on k with f x <= 1 exactly on    *)
(* h(r). If v(y) <= v(x) then f x <= f y, since x / y is in h(r)             *)
(* (DVR_ABSOLUTE_VALUE_VALUATION_LE). Two such absolute values f and g that  *)
(* agree at a nonzero t with f t < 1 agree everywhere: v(t) = N > 0, and for *)
(* v(x) = p - q the elements x^N t^q and t^p have the same valuation, so     *)
(* f(x)^N f(t)^q = f(t)^p, and likewise for g (DVR_ABSOLUTE_VALUE_UNIQUE).   *)
(* ------------------------------------------------------------------------- *)

let DVR_ABSOLUTE_VALUE_VALUATION_LE = prove
 (`!r k (h:A->B) m f x y.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        absolute_value k f /\
        (!x. x IN ring_carrier k
             ==> (f x <= &1 <=> x IN IMAGE h (ring_carrier r))) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (r,k) h m y <= dedekind_valuation (r,k) h m x
        ==> f x <= f y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (y:B) /\ ~(ring_inv k y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul k x (ring_inv k (y:B))` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier k /\ ~(z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN IMAGE (h:A->B) (ring_carrier r)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SMT_TAC[DEDEKIND_VALUATION_MUL; DEDEKIND_VALUATION_INV;
      RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->real) x = f z * f y` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID];
    ASM_SMT_TAC[REAL_LE_RMUL]]);;

let DVR_ABSOLUTE_VALUE_UNIQUE = prove
 (`!r k (h:A->B) f g t.
        DVR r /\ field_of_fractions (r,k) h /\
        absolute_value k f /\ absolute_value k g /\
        (!x. x IN ring_carrier k
             ==> (f x <= &1 <=> x IN IMAGE h (ring_carrier r))) /\
        (!x. x IN ring_carrier k
             ==> (g x <= &1 <=> x IN IMAGE h (ring_carrier r))) /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\ f t < &1 /\ f t = g t
        ==> !x. x IN ring_carrier k ==> f x = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [DVR]) THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_DEF] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < dedekind_valuation (r,k) (h:A->B) m t` ASSUME_TAC THENL
   [REWRITE_TAC[INT_LT_LE] THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `t:B` o REWRITE_RULE[EXTENSION] o CONJUNCT1) THEN
      ASM_SMT_TAC[];
      DISCH_THEN(ASSUME_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`;
                     `f:B->real`; `ring_1 k:B`; `t:B`]
        DVR_ABSOLUTE_VALUE_VALUATION_LE) THEN
      ASM_SMT_TAC[RING_1; DEDEKIND_VALUATION_1; ABSOLUTE_VALUE_1;
        FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 k` THENL
   [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `?N. dedekind_valuation (r,k) (h:A->B) m t = &N`
  (X_CHOOSE_TAC `N:num`) THENL
   [ASM_MESON_TAC[INT_OF_NUM_EXISTS; INT_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `?p q. dedekind_valuation (r,k) (h:A->B) m x = &p - &q`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[INT_IMAGE; INT_SUB_RZERO; INT_SUB_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!av:B->real.
        absolute_value k av /\
        (!x. x IN ring_carrier k
             ==> (av x <= &1 <=> x IN IMAGE (h:A->B) (ring_carrier r)))
        ==> av x pow N * av t pow q = av t pow p`
  (fun th -> MP_TAC(SPEC `f:B->real` th) THEN
             MP_TAC(SPEC `g:B->real` th)) THENL
   [X_GEN_TAC `av:B->real` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
    ABBREV_TAC `u = ring_mul k (ring_pow k x N) (ring_pow k (t:B) q)` THEN
    ABBREV_TAC `w = ring_pow k (t:B) p` THEN
    SUBGOAL_THEN
     `(u:B) IN ring_carrier k /\ ~(u = ring_0 k) /\
      (w:B) IN ring_carrier k /\ ~(w = ring_0 k) /\
      dedekind_valuation (r,k) (h:A->B) m u =
      dedekind_valuation (r,k) h m w`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
       INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
       DEDEKIND_VALUATION_MUL; DEDEKIND_VALUATION_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(av:B->real) u = av w` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
     ASM_SMT_TAC[DVR_ABSOLUTE_VALUE_VALUATION_LE; INT_LE_REFL];
      MAP_EVERY EXPAND_TAC ["u"; "w"] THEN
      ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL]];
    ASM_SMT_TAC[absolute_value; REAL_EQ_MUL_RCANCEL; REAL_POW_EQ_0;
      REAL_POW_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Valuation subrings. The unit ball of a nonarchimedean absolute value on a *)
(* field is a valuation subring                                              *)
(* (NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING). If a valuation              *)
(* subring b of the fraction field k of a DVR r contains h(r) and some x     *)
(* with v(x) < 0, then for every nonzero y, with N = |v(y)|, y x^-N is in    *)
(* h(r) and x^N in b, so b = k (DVR_VALUATION_SUBRING_OVERRING).             *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING = prove
 (`!(k:A ring) f.
        field k /\ nonarchimedean_absolute_value k f
        ==> valuation_subring k {x | x IN ring_carrier k /\ f x <= &1}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [NONARCHIMEDEAN_ABSOLUTE_VALUE]) THEN
  ASM_SIMP_TAC[valuation_subring; subring_of; SUBSET; IN_ELIM_THM; RING_0;
    RING_1; RING_NEG; RING_ADD; RING_MUL; ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_NEG;
    FIELD_NONTRIVIAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_0; REAL_ARITH `x = &0 ==> x <= &1:real`];
    REWRITE_TAC[REAL_LE_REFL];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[REAL_LE_MUL2];
    ASM_SMT_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT; ABSOLUTE_VALUE_1;
      FIELD_NONTRIVIAL; REAL_LT_MUL2]]);;

let DVR_VALUATION_SUBRING_OVERRING = prove
 (`!(r:A ring) (k:B ring) h b.
        DVR r /\ field_of_fractions (r,k) h /\
        valuation_subring k b /\ IMAGE h (ring_carrier r) SUBSET b /\
        ~(b = ring_carrier k)
        ==> b = IMAGE h (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  REWRITE_TAC[EXISTS_UNIQUE_DEF] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `x = ring_0 k:B` THEN ASM_REWRITE_TAC[GSYM INT_NOT_LT] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(b = ring_carrier(k:B ring))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y = ring_0 k:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier k /\ ring_unit k x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (x:B) n IN b` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `?N. &N = abs(dedekind_valuation (r,k) (h:A->B) m y)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(abs(dedekind_valuation (r,k) (h:A->B) m y))` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k y (ring_pow k (ring_inv k x) N) IN
    IMAGE (h:A->B) (ring_carrier r)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; RING_POW; RING_INV] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `~(ring_pow k (ring_inv k x) N = ring_0 k:B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_INV; RING_UNIT_INV;
       RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL; RING_POW; RING_INV] THEN
    SUBGOAL_THEN `~(ring_inv k x = ring_0 k:B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_INV; RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_POW; RING_INV; DEDEKIND_VALUATION_INV] THEN
    SUBGOAL_THEN
     `&N * &1 <= &N * --(dedekind_valuation (r,k) (h:A->B) m x)`
    MP_TAC THENL
     [ASM_SMT_TAC[INT_LE_LMUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_POW; RING_INV; RING_MUL_POW; RING_MUL_LINV;
    RING_POW_ONE; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Integral closures and ramification. For l algebraic over the fraction     *)
(* field of r, every x in l has a multiple d x integral over r with d        *)
(* nonzero in r (FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE), so l is the fraction *)
(* field of the integral closure (INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS). For  *)
(* an integral extension f of DVRs r, s with maximal ideals m, M, the ideal  *)
(* M contracts to m (INTEGRAL_EXTENSION_MAXIMAL_IDEAL), v_M = e v_m on the   *)
(* fraction field of r, with e the ramification index                        *)
(* (DEDEKIND_VALUATION_RAMIFICATION_INDEX of ANT/relative_split.ml), and e   *)
(* is nonzero (DEDEKIND_RAMIFICATION_INDEX_NONZERO); together,               *)
(* DVR_INTEGRAL_EXTENSION_RAMIFICATION.                                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS = prove
 (`!(r:A ring) (l:B ring) h.
        field_extension(fraction_ring r,l) h /\
        algebraic_extension(fraction_ring r,l) h
        ==> field_of_fractions
             (subring_generated l
               {x | integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) x},
              l) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_CLOSURE_SUBRING) THEN
  REWRITE_TAC[field_of_fractions] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension];
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `h:(A#A->bool)->B`; `x:B`]
      FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension; FRACTION_FIELD;
                  FIELD_OF_FRACTIONS_FRACTION_RING];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul l ((h:(A#A->bool)->B)
                    (ring_fractionate r {a:A | ring_regular r a} d)) x`;
      `(h:(A#A->bool)->B)(ring_fractionate r {a:A | ring_regular r a} d)`] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM; I_THM] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
  CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_IMAGE; o_THM; ring_regular];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_MONOMORPHISM_FRACTIONATE;
      RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_REGULAR_0; field_extension; FRACTION_FIELD;
      INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; ring_regular]]);;

let DVR_INTEGRAL_EXTENSION_RAMIFICATION = prove
 (`!r s k l (f:A->C) (i:A->B) (i':C->D) (j:B->D) m M.
        DVR r /\ DVR s /\ maximal_ideal r m /\ maximal_ideal s M /\
        integral_extension (r,s) f /\ ring_monomorphism(r,s) f /\
        field_of_fractions (r,k) i /\ field_of_fractions (s,l) i' /\
        ring_homomorphism(k,l) j /\
        (!a. a IN ring_carrier r ==> j(i a) = i'(f a))
        ==> {a | a IN ring_carrier r /\ f a IN M} = m /\
            ~(ramification_index (r,s) f M = 0) /\
            !x. x IN ring_carrier k /\ ~(x = ring_0 k)
                ==> dedekind_valuation (s,l) i' M (j x) =
                    &(ramification_index (r,s) f M) *
                    dedekind_valuation (r,k) i m x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_of_fractions]
   (ASSUME `field_of_fractions (r:A ring,k:B ring) (i:A->B)`)) THEN
  STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_of_fractions]
   (ASSUME `field_of_fractions (s:C ring,l:D ring) (i':C->D)`)) THEN
  SUBGOAL_THEN `{a | a IN ring_carrier r /\ (f:A->C) a IN M} = m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_EXTENSION_MAXIMAL_IDEAL; local_ring;
      MAXIMAL_IMP_PRIME_IDEAL; DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `k:B ring`; `l:D ring`; `f:A->C`;
                 `i:A->B`; `i':C->D`; `j:B->D`; `M:C->bool`]
    DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SMT_TAC[DEDEKIND_RAMIFICATION_INDEX_NONZERO; MAXIMAL_IMP_PRIME_IDEAL;
    MAXIMAL_IDEAL_0; DVR; DVR_IMP_DEDEKIND]);;

(* ------------------------------------------------------------------------- *)
(* The extension. Under the hypotheses of COMPLETE_DVR_INTEGRAL_CLOSURE the  *)
(* integral closure O_l of r is a DVR with a maximal ideal M; let e be the   *)
(* ramification index and d = c rpow inv(&e) > 1. Then g x = d zpow --v_M(x) *)
(* is a nonarchimedean absolute value on l with unit ball O_l                *)
(* (DEDEKIND_VALUATION_ABSOLUTE_VALUE, DVR_DEDEKIND_VALUATION), and          *)
(* g(h x) = (d pow e) zpow --v_m(x) = f x. For uniqueness, the unit ball of  *)
(* another extension g' is a valuation subring of l (section 2) containing   *)
(* O_l, because valuation subrings are integrally closed                     *)
(* (VALUATION_SUBRING_INTEGRAL_ELEMENT), and not all of l, because           *)
(* g'(h t) < 1 for t nonzero in m; so it is O_l, and g' = g by section 1.    *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_ABSOLUTE_VALUE_EXTENSION = prove
 (`!r (l:B ring) h n b m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n b /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r)) /\
        &1 < c /\
        (!x. f x =
             if x = ring_0(fraction_ring r) then &0
             else c zpow
                  --(dedekind_valuation (r,fraction_ring r)
                       (ring_fractionate r {a:A | ring_regular r a}) m x))
        ==> ?g. nonarchimedean_absolute_value l g /\
                (!x. x IN ring_carrier(fraction_ring r) ==> g(h x) = f x) /\
                (!x. x IN ring_carrier l
                     ==> (g x <= &1 <=>
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           x)) /\
                (!g'. nonarchimedean_absolute_value l g' /\
                      (!x. x IN ring_carrier(fraction_ring r)
                           ==> g'(h x) = f x)
                      ==> !x. x IN ring_carrier l ==> g' x = g x)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC
   `ic = {x | integral_element (r:A ring,l) ((h:(A#A->bool)->B) o j) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ local_ring r /\ ~field r /\
    prime_ideal r m /\ ~(m = {ring_0 r}) /\
    field_of_fractions (r,fraction_ring r) (j:A->A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; FIELD_OF_FRACTIONS_FRACTION_RING;
     MAXIMAL_IMP_PRIME_IDEAL; DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR;
     MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `b:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `M:B->bool` STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `finite_extension (fraction_ring r,l) (h:(A#A->bool)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[finite_extension] THEN
    EXISTS_TAC `IMAGE (b:num->B) {i | i < n}` THEN
    MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                   `l:B ring`; `n:num`; `b:num->B`] FREE_BASIS_FIELD) THEN
    ASM_SMT_TAC[ring_basis; ring_spanning; FINITE_IMAGE; FINITE_NUMSEG_LT;
      FIELD_EXTENSION_IMP_HOMOMORPHISM; field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(r:A ring,l) ((h:(A#A->bool)->B) o j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_COMPOSE; FIELD_EXTENSION_IMP_MONOMORPHISM;
      RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r:A ring,subring_generated l ic)
      ((h:(A#A->bool)->B) o j) /\
    integral_extension (r:A ring,subring_generated l ic)
      ((h:(A#A->bool)->B) o j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_INTO_SUBRING; integral_extension;
                 RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                 `fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                 `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
                 `j:A->A#A->bool`; `I:B->B`;
                 `h:(A#A->bool)->B`; `m:A->bool`; `M:B->bool`]
    DVR_INTEGRAL_EXTENSION_RAMIFICATION) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; o_THM; I_THM] THEN
  ABBREV_TAC
   `e = ramification_index (r:A ring,subring_generated l ic)
          ((h:(A#A->bool)->B) o j) M` THEN
  STRIP_TAC THEN
  ABBREV_TAC `d = c rpow inv(&e)` THEN
  SUBGOAL_THEN `&1 < d /\ d pow e = (c:real)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_LT_1; REAL_LT_INV_EQ; RPOW_POW; RPOW_RPOW;
     REAL_MUL_LINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `gl = \x. if x = ring_0(l:B ring) then &0
             else d zpow
                  --(dedekind_valuation (subring_generated l ic,l) I M x)` THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value l (gl:B->real) /\
    !x. x IN ring_carrier l ==> (gl x <= &1 <=> x IN ic)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (ic:B->bool)`; `l:B ring`; `I:B->B`; `M:B->bool`;
      `d:real`; `gl:B->real`] DEDEKIND_VALUATION_ABSOLUTE_VALUE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; DVR;
       MAXIMAL_IDEAL_0];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `l:B ring`; `I:B->B`;
                   `M:B->bool`] DVR_DEDEKIND_VALUATION) THEN
    ASM_SIMP_TAC[IMAGE_I; IN_ELIM_THM; EXTENSION;
      CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(fraction_ring r)
        ==> (gl:B->real)(h x) = f(x:A#A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A#A->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "gl" THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:(A#A->bool)->B) x = ring_0 l <=> x = ring_0(fraction_ring r)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_ZPOW_ZPOW; REAL_ZPOW_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `gl:B->real` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "ic" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  X_GEN_TAC `g':B->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    SUBGOAL_THEN
     `!x. x IN ring_carrier(fraction_ring r)
          ==> (g':B->real)(h x) = gl(h(x:A#A->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[th]; ALL_TAC])) THEN
  SUBGOAL_THEN `?t:A. t IN m /\ ~(t = ring_0 r)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(r,fraction_ring r) (j:A->A#A->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\
    (j:A->A#A->bool) t IN ring_carrier(fraction_ring r) /\
    ~(j t = ring_0(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
     RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
     RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < dedekind_valuation (r,fraction_ring r) j m ((j:A->A#A->bool) t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_VALUATION_PRIME_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(A#A->bool)->B)(j(t:A)) IN ring_carrier l /\ ~(h(j t) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gl:B->real)((h:(A#A->bool)->B)(j(t:A))) < &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `c:real` REAL_ZPOW_0)] THEN
    ASM_SMT_TAC[REAL_ZPOW_MONO_LT];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!x. x IN ring_carrier(fraction_ring r)
        ==> (gl:B->real)(h x) = f(x:A#A->bool)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `bb = {x | x IN ring_carrier l /\ (g':B->real) x <= &1}` THEN
  SUBGOAL_THEN `valuation_subring l (bb:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING; field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((h:(A#A->bool)->B) o (j:A->A#A->bool)) (ring_carrier r)
    SUBSET bb`
  ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN
    UNDISCH_TAC
     `IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ic:B->bool) SUBSET bb` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `subring_generated l (bb:B->bool)`;
                   `l:B ring`; `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
                   `I:B->B`; `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
                   `I:B->B`; `x:B`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(x:B) IN ic` THEN EXPAND_TAC "ic" THEN
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bb = ring_carrier(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `absolute_value l (g':B->real) /\ field(l:B ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; field_of_fractions];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l ((h:(A#A->bool)->B)(j(t:A))) IN bb` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    EXPAND_TAC "bb" THEN ASM_SIMP_TAC[IN_ELIM_THM; RING_INV; ABSOLUTE_VALUE_INV;
      REAL_NOT_LE] THEN
    ASM_SMT_TAC[REAL_INV_1_LT; ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `bb = (ic:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `l:B ring`; `I:B->B`;
                   `bb:B->bool`] DVR_VALUATION_SUBRING_OVERRING) THEN
    ASM_SMT_TAC[IMAGE_I; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `l:B ring`; `I:B->B`;
                 `g':B->real`; `gl:B->real`; `(h:(A#A->bool)->B)(j(t:A))`]
    DVR_ABSOLUTE_VALUE_UNIQUE) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; IMAGE_I;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  UNDISCH_TAC `bb = (ic:B->bool)` THEN EXPAND_TAC "bb" THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic extensions. If K has characteristic 0 and l is algebraic over   *)
(* K, every finite set s of l generates with K a finite extension L_s        *)
(* (FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION), of degree nonzero in K,  *)
(* to which section 4 applies                                                *)
(* (COMPLETE_DVR_ABSOLUTE_VALUE_FINITELY_GENERATED). The restriction of a    *)
(* nonarchimedean absolute value to a subring is one                         *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED), so by uniqueness the   *)
(* extensions g_s on the L_s agree where both are defined, and               *)
(* g x = g_{x}(x) is the unique nonarchimedean extension of f to l, with     *)
(* unit ball the integral closure of r                                       *)
(* (COMPLETE_DVR_ABSOLUTE_VALUE_ALGEBRAIC_EXTENSION); the axioms at x, y are *)
(* those of g_{x,y}. For r = Z_p and c = p this gives the absolute value of  *)
(* any algebraic extension of Q_p, for instance an algebraic closure, and it *)
(* is <= 1 exactly on the elements integral over Z_p                         *)
(* (PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE).                               *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED = prove
 (`!(l:A ring) s t f.
        nonarchimedean_absolute_value (subring_generated l t) f /\
        ring_carrier(subring_generated l s) SUBSET
        ring_carrier(subring_generated l t)
        ==> nonarchimedean_absolute_value (subring_generated l s) f`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; SUBRING_GENERATED]);;

let COMPLETE_DVR_ABSOLUTE_VALUE_FINITELY_GENERATED = prove
 (`!r (l:B ring) h m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_char(fraction_ring r) = 0 /\
        algebraic_extension(fraction_ring r,l) h /\ &1 < c /\
        (!x. f x =
             if x = ring_0(fraction_ring r) then &0
             else c zpow
                  --(dedekind_valuation (r,fraction_ring r)
                       (ring_fractionate r {a:A | ring_regular r a}) m x))
        ==> !s. FINITE s /\ s SUBSET ring_carrier l
                ==> ?g. nonarchimedean_absolute_value
                         (subring_generated l
                           (IMAGE h (ring_carrier(fraction_ring r)) UNION s))
                         g /\
                        (!x. x IN ring_carrier(fraction_ring r)
                             ==> g(h x) = f x) /\
                        (!x. x IN ring_carrier
                                  (subring_generated l
                                    (IMAGE h (ring_carrier(fraction_ring r))
                                     UNION s))
                             ==> (g x <= &1 <=>
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) x)) /\
                        (!g'. nonarchimedean_absolute_value
                               (subring_generated l
                                 (IMAGE h (ring_carrier(fraction_ring r))
                                  UNION s)) g' /\
                              (!x. x IN ring_carrier(fraction_ring r)
                                   ==> g'(h x) = f x)
                              ==> !x. x IN ring_carrier
                                        (subring_generated l
                                          (IMAGE h
                                            (ring_carrier(fraction_ring r))
                                           UNION s))
                                      ==> g' x = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
  ABBREV_TAC
   `L = subring_generated l
         (IMAGE (h:(A#A->bool)->B) (ring_carrier(fraction_ring r)) UNION
          s)` THEN
  SUBGOAL_THEN `finite_extension (fraction_ring r,L) (h:(A#A->bool)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION;
     algebraic_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `L:B ring`; `h:(A#A->bool)->B`;
                 `extension_degree(fraction_ring r,L) (h:(A#A->bool)->B)`;
                 `b:num->B`; `m:A->bool`; `c:real`; `f:(A#A->bool)->real`]
    COMPLETE_DVR_ABSOLUTE_VALUE_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; EXTENSION_DEGREE_EQ_0;
     finite_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:B->real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
                 `(h:(A#A->bool)->B) o
                  ring_fractionate r {a:A | ring_regular r a}`;
                 `ring_carrier(L:B ring)`; `x:B`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  EXPAND_TAC "L" THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
              SUBRING_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
        RING_MONOMORPHISM_FRACTIONATE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
        algebraic_extension];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      SUBGOAL_THEN
       `ring_fractionate r {a:A | ring_regular r a} a IN
        ring_carrier(fraction_ring r)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
          RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
          FIELD_EXTENSION_IMP_HOMOMORPHISM; algebraic_extension];
        ASM SET_TAC[]]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let COMPLETE_DVR_ABSOLUTE_VALUE_ALGEBRAIC_EXTENSION = prove
 (`!r (l:B ring) h m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_char(fraction_ring r) = 0 /\
        algebraic_extension(fraction_ring r,l) h /\ &1 < c /\
        (!x. f x =
             if x = ring_0(fraction_ring r) then &0
             else c zpow
                  --(dedekind_valuation (r,fraction_ring r)
                       (ring_fractionate r {a:A | ring_regular r a}) m x))
        ==> ?g. nonarchimedean_absolute_value l g /\
                (!x. x IN ring_carrier(fraction_ring r) ==> g(h x) = f x) /\
                (!x. x IN ring_carrier l
                     ==> (g x <= &1 <=>
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           x)) /\
                (!g'. nonarchimedean_absolute_value l g' /\
                      (!x. x IN ring_carrier(fraction_ring r)
                           ==> g'(h x) = f x)
                      ==> !x. x IN ring_carrier l ==> g' x = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL COMPLETE_DVR_ABSOLUTE_VALUE_FINITELY_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ik = IMAGE (h:(A#A->bool)->B) (ring_carrier(fraction_ring r))` THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(B->bool)->B->real` (LABEL_TAC "gprop") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `ik SUBSET ring_carrier(l:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "ik" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM; algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET ring_carrier(l:B ring)
        ==> ik UNION s SUBSET ring_carrier(subring_generated l (ik UNION s))`
  (LABEL_TAC "inc") THENL
   [ASM_SMT_TAC[SUBRING_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. FINITE s /\ s SUBSET ring_carrier(l:B ring) /\
          x IN ring_carrier(subring_generated l (ik UNION s))
          ==> (G:(B->bool)->B->real) s x = G {x} x`
  (LABEL_TAC "compat") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated l (ik UNION {x:B})) SUBSET
      ring_carrier(subring_generated l (ik UNION s))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_GENERATED_MINIMAL; SUBRING_SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_SING; NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED;
      RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `\x:B. (G:(B->bool)->B->real) {x} x` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SING; NONARCHIMEDEAN_ABSOLUTE_VALUE;
       SUBRING_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[AND_FORALL_THM; TAUT
     `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {x:B,y} /\ {x,y} SUBSET ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_SING; INSERT_SUBSET;
                      SING_SUBSET];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL;
      RING_ADD; SUBRING_GENERATED; NONARCHIMEDEAN_ABSOLUTE_VALUE];
    X_GEN_TAC `x:A#A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:(A#A->bool)->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_SING];
    ASM_SMT_TAC[FINITE_SING];
    ASM_SMT_TAC[FINITE_SING; NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED;
      SUBRING_GENERATED_RING_CARRIER; RING_CARRIER_SUBRING_GENERATED_SUBSET]]);;

let PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE = prove
 (`!p (l:B ring) h.
        prime p /\ algebraic_extension(padic_number_field p,l) h
        ==> ?g. nonarchimedean_absolute_value l g /\
                (!x. x IN ring_carrier(padic_number_field p)
                     ==> g(h x) =
                         if x = ring_0(padic_number_field p) then &0
                         else &p zpow
                              --(dedekind_valuation
                                   (padic_integer_ring p,padic_number_field p)
                                   (padic_integer_inclusion p)
                                   (ideal_generated (padic_integer_ring p)
                                     {padic_integer_map p (&p)}) x)) /\
                (!x. x IN ring_carrier l
                     ==> (g x <= &1 <=>
                          integral_element (padic_integer_ring p,l)
                           (h o padic_integer_inclusion p) x)) /\
                (!g'. nonarchimedean_absolute_value l g' /\
                      (!x. x IN ring_carrier(padic_number_field p)
                           ==> g'(h x) = g(h x))
                      ==> !x. x IN ring_carrier l ==> g' x = g x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `l:B ring`; `h:padic_number->B`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
    `&p:real`;
    `\x. if x = ring_0(padic_number_field p) then &0
         else &p zpow
              --(dedekind_valuation
                   (padic_integer_ring p,padic_number_field p)
                   (padic_integer_inclusion p)
                   (ideal_generated (padic_integer_ring p)
                     {padic_integer_map p (&p)}) x)`]
   COMPLETE_DVR_ABSOLUTE_VALUE_ALGEBRAIC_EXTENSION) THEN
  ASM_SMT_TAC[padic_number_field; padic_integer_inclusion; PRIME_GE_2;
    INTEGER_RING_CHAR; RING_CHAR_MONOMORPHIC_IMAGE;
    RING_MONOMORPHISM_FRACTIONATE]);;
