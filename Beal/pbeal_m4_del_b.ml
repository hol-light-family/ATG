(* ========================================================================= *)
(* Support file of Beal/pbeal_m4_del.ml: the lift of a number field to the   *)
(* thickening and Newton's formula for it.                                   *)
(*                                                                           *)
(* Loaded by Beal/pbeal_m4_del.ml. For a finite set s of algebraic numbers   *)
(* the field l = subfield_generated algebraic_numbers s is a finite          *)
(* separable extension of the rationals, hence formally smooth               *)
(* (FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH of                            *)
(* FLT/hochschilddiscr.ml), and the embedding of l into C_p lifts to a       *)
(* ring homomorphism v from l to the thickening b along the square-zero      *)
(* epimorphism e (FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM of                *)
(* FLT/formalsmooth.ml): PBEAL_M4_DEL_LIFT. For an integral t in l,          *)
(* v t = j<t> + j(xi) z (PBEAL_M4_DEL_COORD), and for every integer          *)
(* polynomial Q with Q(t) = 0 and Q(<t>) = xi q the first-order Taylor       *)
(* expansion of 0 = v(Q(t)) = Q(v t) gives theta(q) = - e(z) Q'(t)           *)
(* (PBEAL_M4_DEL_LIFT_NEWTON). Taking for Q an integer polynomial of least   *)
(* degree vanishing at t, whose derivative does not vanish at t              *)
(* (PBEAL_M4_DEL_SIMPLE_ROOT), the coefficient pbeal_del p f t of the        *)
(* definition is e(z) (PBEAL_M4_DEL_KEY). PBEAL_M4_DEL_STRUCT packs the      *)
(* thickening, the lift and the coordinates for Beal/pbeal_m4_del.ml.        *)
(* General lemmas: PBEAL_M4_DEL_HOM_POLY (a ring homomorphism from a         *)
(* subring of the complex numbers applied to an integer polynomial written   *)
(* with vsum), PBEAL_M4_DEL_HOM_RSUM (the same for ring_sum),                *)
(* PBEAL_M4_DEL_TAYLOR (first-order Taylor expansion of an integer           *)
(* polynomial at x + e with e e = 0 in any ring), PBEAL_M4_DEL_QUOT (Q(<t>)  *)
(* is a multiple of xi when Q(t) = 0), PBEAL_M4_DEL_BRK (the bracket at the  *)
(* slot 0 is the chosen root system).                                        *)
(* Inputs: Beal/pbeal_m4_del_a.ml (PBEAL_M4_DEL_BASIC,                       *)
(* PBEAL_M4_DEL_THK_EXISTS, the tactic PBEAL_M4_DEL_RING_TAC),               *)
(* PBEAL_M4_KERNEL, PBEAL_M4_THETA_HOM, PBEAL_M4_THETA_BRK                   *)
(* (Beal/pbeal_m4_theta.ml), PBEAL_M4_ROOTS (Beal/pbeal_m4_roots.ml).        *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/pbeal_m4_roots.ml";;
needs "Beal/pbeal_m4_ainf.ml";;
needs "Beal/pbeal_m4_theta.ml";;
needs "Beal/pbeal_m4_del_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer polynomials given by coefficient sequences under ring             *)
(* homomorphisms, and the first-order Taylor expansion at a square-zero      *)
(* increment.                                                                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_DEL_HOM_POLY = prove
 (`!(l:complex ring) (b:B ring) v.
        ring_homomorphism (l,b) v /\
        ring_0 l = Cx(&0) /\ ring_add l = (+) /\ ring_mul l = ( * ) /\
        ring_pow l = (pow) /\ ring_of_int l = (\n. Cx(real_of_int n))
        ==> !t (c:num->int) (ex:num->num) m.
              t IN ring_carrier l
              ==> !n. vsum(m..n) (\i. Cx(real_of_int(c i)) * t pow (ex i))
                      IN ring_carrier l /\
                      v(vsum(m..n) (\i. Cx(real_of_int(c i)) * t pow (ex i))) =
                      ring_sum b (m..n)
                        (\i. ring_mul b (ring_of_int b (c i))
                                        (ring_pow b (v t) (ex i)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `Cx(&0) = ring_0 l /\ (!x y:complex. x + y = ring_add l x y) /\
      (!t (c:num->int) (ex:num->num) i.
          Cx(real_of_int(c i)) * t pow (ex i) =
          ring_mul l (ring_of_int l (c i)) (ring_pow l t (ex i)))`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[th]; ALL_TAC]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. ring_mul l (ring_of_int l ((c:num->int) i))
                   (ring_pow l t ((ex:num->num) i)) IN ring_carrier l /\
        ring_mul b (ring_of_int b (c i)) (ring_pow b ((v:complex->B) t) (ex i))
        IN ring_carrier b /\
        v(ring_mul l (ring_of_int l (c i)) (ring_pow l t (ex i))) =
        ring_mul b (ring_of_int b (c i)) (ring_pow b (v t) (ex i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RING_OF_INT; RING_POW;
     RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_INT;
     RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  INDUCT_TAC THEN
  ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; RING_SUM_CLAUSES_NUMSEG; COMPLEX_VEC_0;
    RING_0; RING_HOMOMORPHISM_0; RING_ADD; RING_HOMOMORPHISM_ADD]);;

let PBEAL_M4_DEL_HOM_RSUM = prove
 (`!(r:A ring) (b:B ring) j y (c:num->int) (ex:num->num) m n.
        ring_homomorphism (r,b) j /\ y IN ring_carrier r
        ==> j(ring_sum r (m..n)
               (\i. ring_mul r (ring_of_int r (c i)) (ring_pow r y (ex i)))) =
            ring_sum b (m..n)
               (\i. ring_mul b (ring_of_int b (c i))
                               (ring_pow b (j y) (ex i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i. ring_mul r (ring_of_int r ((c:num->int) i))
                    (ring_pow r (y:A) ((ex:num->num) i))`; `m..n`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SMT_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_INT; RING_POW; RING_SUM_EQ;
    o_THM; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_POW]);;

let PBEAL_M4_DEL_POW_TAYLOR = prove
 (`!(b:B ring) x e i.
        x IN ring_carrier b /\ e IN ring_carrier b /\
        ring_mul b e e = ring_0 b
        ==> ring_pow b (ring_add b x e) i =
            ring_add b (ring_pow b x i)
              (ring_mul b e
                 (ring_mul b (ring_of_num b i) (ring_pow b x (i - 1))))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num; SUB_0] THEN
    PBEAL_M4_DEL_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_pow; ring_of_num; SUC_SUB1] THEN
  UNDISCH_TAC `ring_mul b e e:B = ring_0 b` THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[ring_pow; ring_of_num; SUB_0; SUC_SUB1] THEN
  PBEAL_M4_DEL_RING_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM]);;

let PBEAL_M4_DEL_TAYLOR = prove
 (`!(b:B ring) x e (c:num->int) n.
        x IN ring_carrier b /\ e IN ring_carrier b /\
        ring_mul b e e = ring_0 b
        ==> ring_sum b (0..n)
              (\i. ring_mul b (ring_of_int b (c i))
                              (ring_pow b (ring_add b x e) i)) =
            ring_add b
              (ring_sum b (0..n)
                 (\i. ring_mul b (ring_of_int b (c i)) (ring_pow b x i)))
              (ring_mul b e
                 (ring_sum b (1..n)
                    (\i. ring_mul b (ring_of_int b (&i * c i))
                                    (ring_pow b x (i - 1)))))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `1 <= SUC n`;
              ARITH_RULE `~(1 = 0)`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_POW; RING_ADD] THENL
   [REWRITE_TAC[ring_pow] THEN PBEAL_M4_DEL_RING_TAC THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_DEL_POW_TAYLOR; SUC_SUB1; RING_OF_INT_MUL;
               RING_OF_INT_OF_NUM] THEN
  PBEAL_M4_DEL_RING_TAC THEN
  ASM_SIMP_TAC[RING_SUM; RING_OF_INT; RING_OF_NUM; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a number field to the thickening (formal smoothness of a      *)
(* finite separable extension, from the library).                            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_DEL_ALG_OPS = prove
 (`(ring_0 algebraic_numbers = Cx(&0) /\
    ring_add algebraic_numbers = (+) /\
    ring_mul algebraic_numbers = ( * ) /\
    ring_pow algebraic_numbers = (pow) /\
    ring_of_int algebraic_numbers = (\n. Cx(real_of_int n))) /\
   (!s. ring_0 (subfield_generated algebraic_numbers s) = Cx(&0) /\
        ring_add (subfield_generated algebraic_numbers s) = (+) /\
        ring_mul (subfield_generated algebraic_numbers s) = ( * ) /\
        ring_pow (subfield_generated algebraic_numbers s) = (pow) /\
        ring_of_int (subfield_generated algebraic_numbers s) =
        (\n. Cx(real_of_int n)))`,
  ASM_SMT_TAC[SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
    RING_OF_INT_SUBFIELD_GENERATED; ALGEBRAIC_NUMBERS;
    ALGEBRAIC_NUMBERS_ARITH]);;

let PBEAL_M4_DEL_LIFT = prove
 (`!p f (b:B ring) j e g s.
        prime p /\ pbeal_pabs p f /\ pbeal_m4_del_thk p f b j e g /\
        FINITE s /\ s SUBSET ring_carrier algebraic_numbers
        ==> ?v. ring_homomorphism
                  (subfield_generated algebraic_numbers s,b) v /\
                !x. x IN ring_carrier(subfield_generated algebraic_numbers s)
                    ==> e(v x) = pbeal_cemb f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_m4_del_thk]) THEN
  SUBGOAL_THEN `number_field(subfield_generated algebraic_numbers s)`
  MP_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_ALGEBRAIC;
     FIELD_ALGEBRAIC_NUMBERS; RING_CHAR_ALGEBRAIC_NUMBERS;
     ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS; algebraic_extension];
    ALL_TAC] THEN
  REWRITE_TAC[number_field; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:complex->complex`;
                 `subfield_generated algebraic_numbers {}`;
                 `subfield_generated algebraic_numbers s`]
    FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SEPARABLE_EXTENSION_CHAR0; FINITE_IMP_ALGEBRAIC_EXTENSION;
     RING_CHAR_SUBFIELD_GENERATED];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated algebraic_numbers {}`;
    `subfield_generated algebraic_numbers s`; `I:complex->complex`;
    `b:B ring`; `pbeal_cp f`; `e:B->cp`; `g:complex->B`; `pbeal_cemb f`]
   FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[]];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Brackets; the coordinates of the lift; Newton's formula for the lift.     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_DEL_BRK = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\
          t IN ring_carrier algebraic_numbers /\ f t <= &1
          ==> pbeal_brk p f 0 t IN ring_carrier(pbeal_ainf p f) /\
              pbeal_brk p f 0 t (&0) = pbeal_cemb f t /\
              pbeal_brk p f 0 t = pbeal_roots p f t /\
              pbeal_rootsys p f (pbeal_roots p f t) /\
              pbeal_roots p f t (&0) = pbeal_cemb f t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `pbeal_brk p f 0 t = pbeal_roots p f t` ASSUME_TAC THENL
   [REWRITE_TAC[pbeal_brk; INT_ADD_RID; ETA_AX]; ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_M4_THETA_BRK; PBEAL_M4_ROOTS]);;

let PBEAL_M4_DEL_COORD = prove
 (`!p f (b:B ring) j e g v t.
        prime p /\ pbeal_pabs p f /\ pbeal_m4_del_thk p f b j e g /\
        v t IN ring_carrier b /\ e(v t) = pbeal_cemb f t /\
        t IN ring_carrier algebraic_numbers /\ f t <= &1
        ==> ?z. z IN ring_carrier b /\
                v t = ring_add b (j(pbeal_brk p f 0 t))
                                 (ring_mul b (j(pbeal_xi p f 0)) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BRK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_m4_del_thk]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(j:(int->cp)->B) (pbeal_brk p f 0 t) IN ring_carrier b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_sub b ((v:complex->B) t) (j (pbeal_brk p f 0 t))` o
   check (fun th -> is_forall(concl th) &&
     is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    PBEAL_M4_DEL_RING_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       can (find_term (fun t -> t = `z:B`)) (concl th))) THEN
    SUBGOAL_THEN `(j:(int->cp)->B) (pbeal_xi p f 0) IN ring_carrier b`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[]]);;

let PBEAL_M4_DEL_LIFT_NEWTON = prove
 (`!p f (b:B ring) j e g s v t z (c:num->int) n q.
        prime p /\ pbeal_pabs p f /\ pbeal_m4_del_thk p f b j e g /\
        ring_homomorphism (subfield_generated algebraic_numbers s,b) v /\
        t IN ring_carrier(subfield_generated algebraic_numbers s) /\
        f t <= &1 /\ z IN ring_carrier b /\
        v t = ring_add b (j(pbeal_brk p f 0 t))
                         (ring_mul b (j(pbeal_xi p f 0)) z) /\
        vsum(0..n) (\i. Cx(real_of_int(c i)) * t pow i) = Cx(&0) /\
        q IN ring_carrier(pbeal_ainf p f) /\
        ring_sum (pbeal_ainf p f) (0..n)
           (\i. ring_mul (pbeal_ainf p f)
                  (ring_of_int (pbeal_ainf p f) (c i))
                  (ring_pow (pbeal_ainf p f) (pbeal_brk p f 0 t) i)) =
        ring_mul (pbeal_ainf p f) (pbeal_xi p f 0) q
        ==> pbeal_theta 0 q =
            ring_neg (pbeal_cp f)
              (ring_mul (pbeal_cp f) (e z)
                (pbeal_cemb f
                  (vsum(1..n) (\i. Cx(&i * real_of_int(c i)) *
                                   t pow (i - 1)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BRK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_m4_del_thk]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `X = (j:(int->cp)->B) (pbeal_brk p f 0 t)` THEN
  ABBREV_TAC `XI = (j:(int->cp)->B) (pbeal_xi p f 0)` THEN
  SUBGOAL_THEN `(X:B) IN ring_carrier b /\ (XI:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->cp) z IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul b (ring_mul b XI z) (ring_mul b XI z):B = ring_0 b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. Cx(&i * real_of_int((c:num->int) i)) = Cx(real_of_int(&i * c i))`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[int_mul_th; int_of_num_th]; ALL_TAC] THEN
  ABBREV_TAC
   `DA = ring_sum (pbeal_ainf p f) (1..n)
           (\i. ring_mul (pbeal_ainf p f)
                  (ring_of_int (pbeal_ainf p f) (&i * (c:num->int) i))
                  (ring_pow (pbeal_ainf p f)
                            (pbeal_brk p f 0 t) (i - 1)))` THEN
  SUBGOAL_THEN `DA IN ring_carrier(pbeal_ainf p f)` ASSUME_TAC THENL
   [EXPAND_TAC "DA" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cemb f (vsum(1..n) (\i. Cx(real_of_int(&i * (c:num->int) i)) *
                                  t pow (i - 1))) =
    (DA:int->cp) (&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`algebraic_numbers`; `pbeal_cp f`; `pbeal_cemb f`]
      PBEAL_M4_DEL_HOM_POLY) THEN
    ASM_REWRITE_TAC[PBEAL_M4_DEL_ALG_OPS] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`t:complex`; `\i. &i * (c:num->int) i`; `\i. i - 1`; `1`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o SPEC `n:num`) THEN
    MP_TAC(ISPECL [`pbeal_ainf p f`; `pbeal_cp f`; `pbeal_theta 0`;
                   `pbeal_brk p f 0 t`; `\i. &i * (c:num->int) i`;
                   `\i. i - 1`; `1`; `n:num`] PBEAL_M4_DEL_HOM_RSUM) THEN
    ASM_SIMP_TAC[PBEAL_M4_THETA_HOM] THEN
    ASM_REWRITE_TAC[pbeal_theta; INT_NEG_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated algebraic_numbers s`; `b:B ring`;
                 `v:complex->B`] PBEAL_M4_DEL_HOM_POLY) THEN
  ASM_REWRITE_TAC[PBEAL_M4_DEL_ALG_OPS] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:complex`; `c:num->int`; `\i:num. i`; `0`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:complex->B) (Cx(&0)) = ring_0 b` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; PBEAL_M4_DEL_ALG_OPS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_DEL_TAYLOR; RING_MUL] THEN
  MP_TAC(ISPECL [`pbeal_ainf p f`; `b:B ring`; `j:(int->cp)->B`;
                 `pbeal_brk p f 0 t`; `c:num->int`; `\i:num. i`; `0`; `n:num`]
    PBEAL_M4_DEL_HOM_RSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`pbeal_ainf p f`; `b:B ring`; `j:(int->cp)->B`;
                 `pbeal_brk p f 0 t`; `\i. &i * (c:num->int) i`;
                 `\i. i - 1`; `1`; `n:num`]
    PBEAL_M4_DEL_HOM_RSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(j:(int->cp)->B) (ring_mul (pbeal_ainf p f) (pbeal_xi p f 0) q) =
    ring_mul b XI (j q)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:(int->cp)->B) q IN ring_carrier b /\ j (DA:int->cp) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_add b ((j:(int->cp)->B) q) (ring_mul b z (j (DA:int->cp)))` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> t = `XI:B`)) (concl th) &&
     not(is_exists(rand(snd(dest_forall(concl th))))))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `ring_0 (b:B ring)`)) THEN
    PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> t = `e:B->cp`)) (concl th)
    then ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                      MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]
    else failwith "") THEN
  REWRITE_TAC[pbeal_theta; INT_NEG_0] THEN
  SUBGOAL_THEN
   `(q:int->cp) (&0) IN ring_carrier(pbeal_cp f) /\
    (DA:int->cp) (&0) IN ring_carrier(pbeal_cp f)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An integer polynomial with the simple root t; the quotient by xi; the     *)
(* coefficient of the definition is the coordinate of the lift.              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_DEL_SIMPLE_ROOT = prove
 (`!t. t IN ring_carrier algebraic_numbers
       ==> ?(c:num->int) n.
             vsum(0..n) (\i. Cx(real_of_int(c i)) * t pow i) = Cx(&0) /\
             ~(vsum(1..n) (\i. Cx(&i * real_of_int(c i)) * t pow (i - 1)) =
               Cx(&0))`,
  GEN_TAC THEN
  REWRITE_TAC[IN_ALGEBRAIC_NUMBERS; COMPLEX_PRIME_SUBFIELD_QINC;
              ALGEBRAIC_OVER_QINC_COMPLEX; ALGEBRAIC_NUMBER_EXPLICIT] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `!i. real_of_int(int_of_real((a:num->real) i)) = a i`
  ASSUME_TAC THENL [ASM_MESON_TAC[int_tybij]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\i. int_of_real((a:num->real) i)`; `d:num`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `d:num` num_CASES)
  THENL
   [UNDISCH_TAC `vsum (0..0) (\i. Cx (a i) * t pow i) = Cx (&0)` THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID; CX_INJ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  REWRITE_TAC[ARITH_RULE `k < SUC k`] THEN
  EXISTS_TAC `\j. &(j + 1) * (a:num->real)(j + 1)` THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_ENTIRE; REAL_OF_NUM_EQ; GSYM ADD1;
               NOT_SUC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `1..SUC k`)) (concl th))) THEN
  SUBGOAL_THEN `1..SUC k = 0+1..k+1` SUBST1_TAC THENL
   [REWRITE_TAC[ADD1; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_OFFSET; ADD_SUB; GSYM ADD1]);;

let PBEAL_M4_DEL_QUOT = prove
 (`!p f t (c:num->int) n.
        prime p /\ pbeal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\ f t <= &1 /\
        vsum(0..n) (\i. Cx(real_of_int(c i)) * t pow i) = Cx(&0)
        ==> ?q. q IN ring_carrier(pbeal_ainf p f) /\
                ring_sum (pbeal_ainf p f) (0..n)
                   (\i. ring_mul (pbeal_ainf p f)
                          (ring_of_int (pbeal_ainf p f) (c i))
                          (ring_pow (pbeal_ainf p f) (pbeal_brk p f 0 t) i)) =
                ring_mul (pbeal_ainf p f) (pbeal_xi p f 0) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BRK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MATCH_MP_TAC PBEAL_M4_KERNEL THEN ASM_REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`pbeal_ainf p f`; `pbeal_cp f`; `pbeal_theta 0`;
                 `pbeal_brk p f 0 t`; `c:num->int`;
                 `\i:num. i`; `0`; `n:num`] PBEAL_M4_DEL_HOM_RSUM) THEN
  ASM_SIMP_TAC[PBEAL_M4_THETA_HOM] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `pbeal_cp f`; `pbeal_cemb f`]
    PBEAL_M4_DEL_HOM_POLY) THEN
  ASM_REWRITE_TAC[PBEAL_M4_DEL_ALG_OPS] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:complex`; `c:num->int`; `\i:num. i`; `0`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[pbeal_theta; INT_NEG_0] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; PBEAL_M4_DEL_ALG_OPS]);;

let PBEAL_M4_DEL_DERIV_ALG = prove
 (`!t (c:num->int) n.
        t IN ring_carrier algebraic_numbers
        ==> vsum(1..n) (\i. Cx(&i * real_of_int(c i)) * t pow (i - 1))
            IN ring_carrier algebraic_numbers`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PBEAL_M3_ALG_VSUM THEN
  ASM_SMT_TAC[FINITE_NUMSEG; int_mul_th; int_of_num_th;
    ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M3_ALG_INT]);;

let PBEAL_M4_DEL_KEY = prove
 (`!p f (b:B ring) j e g s v t z.
        prime p /\ pbeal_pabs p f /\ pbeal_m4_del_thk p f b j e g /\
        ring_homomorphism (subfield_generated algebraic_numbers s,b) v /\
        t IN ring_carrier(subfield_generated algebraic_numbers s) /\
        f t <= &1 /\ z IN ring_carrier b /\
        v t = ring_add b (j(pbeal_brk p f 0 t))
                         (ring_mul b (j(pbeal_xi p f 0)) z)
        ==> pbeal_del p f t = e z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->cp) z IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [ASM_SMT_TAC[pbeal_m4_del_thk; RING_HOMOMORPHISM_IN_CARRIER;
     RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `b:B ring`; `j:(int->cp)->B`; `e:B->cp`;
    `g:complex->B`; `s:complex->bool`; `v:complex->B`; `t:complex`; `z:B`]
   PBEAL_M4_DEL_LIFT_NEWTON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "N") THEN
  REWRITE_TAC[pbeal_del] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `D:cp` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->int`; `n:num`; `q:int->cp`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "N" (MP_TAC o SPECL [`c:num->int`; `n:num`; `q:int->cp`]) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `W = pbeal_cemb f
           (vsum(1..n) (\i. Cx(&i * real_of_int((c:num->int) i)) *
                            t pow (i - 1)))` THEN
    SUBGOAL_THEN
     `W IN ring_carrier(pbeal_cp f) /\ ~(W = ring_0(pbeal_cp f))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PBEAL_M4_DEL_DERIV_ALG; PBEAL_M4_CP_CEMB_EQ_0];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`pbeal_cp f`; `ring_sub (pbeal_cp f) D ((e:B->cp) z)`;
                   `W:cp`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul (pbeal_cp f) D W =
        ring_neg (pbeal_cp f) (pbeal_theta 0 q)` THEN
      ASM_REWRITE_TAC[] THEN PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL PBEAL_M4_DEL_SIMPLE_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->int` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL PBEAL_M4_DEL_QUOT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int->cp` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "N" (MP_TAC o SPECL [`c:num->int`; `n:num`; `q:int->cp`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_NEG THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[PBEAL_M4_DEL_DERIV_ALG]]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a number field with the coefficients read off.                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_DEL_STRUCT = prove
 (`!p f s. prime p /\ pbeal_pabs p f /\
          FINITE s /\ s SUBSET ring_carrier algebraic_numbers
          ==> ?j e g v.
                pbeal_m4_del_thk p f (pbeal_m4_del_thick p f) j e g /\
                ring_homomorphism
                  (subfield_generated algebraic_numbers s,
                   pbeal_m4_del_thick p f) v /\
                !t. t IN ring_carrier
                           (subfield_generated algebraic_numbers s) /\
                    f t <= &1
                    ==> ?z. z IN ring_carrier(pbeal_m4_del_thick p f) /\
                            v t = ring_add (pbeal_m4_del_thick p f)
                                    (j(pbeal_brk p f 0 t))
                                    (ring_mul (pbeal_m4_del_thick p f)
                                       (j(pbeal_xi p f 0)) z) /\
                            pbeal_del p f t = e z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_DEL_THK_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:(int->cp)->(int->cp)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:((int->cp)->bool)->cp` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->(int->cp)->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `pbeal_m4_del_thick p f`;
                 `j:(int->cp)->(int->cp)->bool`; `e:((int->cp)->bool)->cp`;
                 `g:complex->(int->cp)->bool`; `s:complex->bool`]
    PBEAL_M4_DEL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:complex->(int->cp)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `t IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `pbeal_m4_del_thick p f`;
                 `j:(int->cp)->(int->cp)->bool`; `e:((int->cp)->bool)->cp`;
                 `g:complex->(int->cp)->bool`;
                 `v:complex->(int->cp)->bool`; `t:complex`]
    PBEAL_M4_DEL_COORD) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:(int->cp)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PBEAL_M4_DEL_KEY THEN
  MAP_EVERY EXISTS_TAC
   [`pbeal_m4_del_thick p f`; `j:(int->cp)->(int->cp)->bool`;
    `g:complex->(int->cp)->bool`; `s:complex->bool`;
    `v:complex->(int->cp)->bool`] THEN
  ASM_REWRITE_TAC[]);;
