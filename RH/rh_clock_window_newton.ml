(* ========================================================================= *)
(* Quadratic convergence of the clock factorization algorithm: vanishing     *)
(* of series below a degree and its calculus, one-sided inverses of series   *)
(* with unit constant term, the cut identity, the stabilization of the       *)
(* coefficients of the Newton iterates (powers of two degrees are correct    *)
(* after logarithmically many steps), and the factorization equation         *)
(* fast x expo x slow = 1 in the limit.                                      *)
(*                                                                           *)
(* Encoding. Series, multisets and the series sring are those of             *)
(* RH/rh_clock_window_series.ml: for an sring r:R sring the series ring      *)
(* rh_clock_window_series r, its operations sring_mul, sring_add,            *)
(* sring_sub, sring_1, sring_0, the coefficients                             *)
(* rh_clock_window_series_coeff s f, and the constant term, the coefficient  *)
(* at rh_clock_window_mset_empty. Matrices, cuts, the iteration and the      *)
(* factors rh_clock_window_fast, rh_clock_window_slow are those of           *)
(* RH/rh_clock_formula_expr.ml and RH/rh_clock_window_definitions.ml:        *)
(* the matrix sring rh_clock_matrix_sring r c for a finite cell set c, the   *)
(* series sring rh_clock_window_series (rh_clock_matrix_sring r c), the      *)
(* letter matrices TT:A->C->C->R with every TT x in rh_clock_matrix r c,     *)
(* and the unit matrix rh_clock_matrix_one r c.                              *)
(*  - Vanishing below the degree n is rh_clock_window_series_vanishes r n f  *)
(*    (the ring r is explicit; coefficients at multisets of size below n     *)
(*    are sring_0 r).                                                        *)
(*  - Series arguments of products, inverses and the cut identity are in     *)
(*    the carrier of the series ring; the cell sets are finite;              *)
(*    RH_CLOCK_WINDOW_SERIES_VANISHES_CUT is stated for every offset.        *)
(*    RH_CLOCK_WINDOW_ITERATE_CARRIER: the iterates and the factors          *)
(*    rh_clock_window_fast, rh_clock_window_slow are series over the matrix  *)
(*    sring.                                                                 *)
(*                                                                           *)
(* Auxiliary lemmas. The steps of the convergence proof are                  *)
(* RH_CLOCK_WINDOW_NEWTON_QUADRATIC, _VANISH_ERROR, _STABLE and _STABLE_LE   *)
(* (the monotonicity step of RH_CLOCK_WINDOW_COEFF_ITERATE). The ring        *)
(* identities are RH_CLOCK_WINDOW_NEWTON_ID_QUAD, _ID_LRI, _ID_SANDWICH,     *)
(* _ID_ASSOC, _ID_STABLE, proved in an arbitrary sring by the tactics        *)
(* RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC (expansion of products) and             *)
(* RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC (each side to a difference P - N of   *)
(* sums of monomials, then P1 + N2 = P2 + N1 by AC normalization), with the  *)
(* lemmas RH_CLOCK_WINDOW_NEWTON_AN_ATOM, _AN_ZERO, _AN_ADD, _AN_SUB,        *)
(* _AN_EQ. Helpers: RH_CLOCK_WINDOW_NEWTON_CARD_SUB, _CARD_LE, _CARD_EQ_0    *)
(* (cardinals of submultisets), _COEFF_ADD, _COEFF_IN, _VANISHES_MONO,       *)
(* _EXPO_IN (the exponential series lies in the series ring), _STABLE_STEP   *)
(* (a factor 1 - p with p vanishing below n keeps the coefficients below n)  *)
(* and RH_CLOCK_WINDOW_SERIES_EQ_OF_VANISHES (two series whose difference    *)
(* vanishes below every degree are equal).                                   *)
(*                                                                           *)
(* Priority: prioritize_num (degrees); ring elements are typed.              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_window_definitions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Vanishing below a degree and its calculus.                                *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_series_vanishes = new_definition
 `rh_clock_window_series_vanishes (r:R sring) (n:num) (f:(A->num)->R) <=>
        !s. rh_clock_window_multiset s /\ rh_clock_window_mset_card s < n
            ==> rh_clock_window_series_coeff s f = sring_0 r`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: cardinals of submultisets.                              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_NEWTON_CARD_SUB = prove
 (`!(s:A->num) t.
        rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
        ==> rh_clock_window_mset_card s =
            rh_clock_window_mset_card t +
            rh_clock_window_mset_card (rh_clock_window_mset_sub s t)`,
  REWRITE_TAC[rh_clock_window_multiset; rh_clock_window_mset_le;
              rh_clock_window_mset_card; rh_clock_window_mset_sub] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum {x | ~((t:A->num) x = 0)} t = nsum {x | ~((s:A->num) x = 0)} t /\
    nsum {x | ~((s:A->num) x - t x = 0)} (\x. s x - t x) =
    nsum {x | ~((s:A->num) x = 0)} (\x. s x - t x)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[NSUM_SUPERSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_ADD; NSUM_EQ]);;

let RH_CLOCK_WINDOW_NEWTON_CARD_LE = prove
 (`!(s:A->num) t.
        rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
        ==> rh_clock_window_mset_card t <= rh_clock_window_mset_card s /\
            rh_clock_window_mset_card (rh_clock_window_mset_sub s t) <=
            rh_clock_window_mset_card s`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_CARD_SUB]);;

let RH_CLOCK_WINDOW_NEWTON_CARD_EQ_0 = prove
 (`!s:A->num.
        rh_clock_window_multiset s
        ==> (rh_clock_window_mset_card s = 0 <=> s = rh_clock_window_mset_empty)`,
  ASM_SMT_TAC[rh_clock_window_multiset; rh_clock_window_mset_card;
    rh_clock_window_mset_empty; NSUM_EQ_0_IFF; FUN_EQ_THM]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_MUL = prove
 (`!(r:R sring) n m (f:(A->num)->R) g.
        f IN sring_carrier(rh_clock_window_series r) /\
        g IN sring_carrier(rh_clock_window_series r) /\
        rh_clock_window_series_vanishes r n f /\
        rh_clock_window_series_vanishes r m g
        ==> rh_clock_window_series_vanishes r (n + m)
              (sring_mul (rh_clock_window_series r) f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier;
              IN_ELIM_THM; rh_clock_window_series_vanishes] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL; SRING_SUM_EQ_0;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_NEWTON_CARD_SUB;
    rh_clock_window_series_coeff; SRING_MUL_LZERO; SRING_MUL_RZERO; SRING_OF_NUM]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_SUB = prove
 (`!(r:R sring) n (f:(A->num)->R) g.
        rh_clock_window_series_vanishes r n f /\
        rh_clock_window_series_vanishes r n g
        ==> rh_clock_window_series_vanishes r n
              (sring_sub (rh_clock_window_series r) f g)`,
  ASM_SMT_TAC[rh_clock_window_series_vanishes; RH_CLOCK_WINDOW_DEF_COEFF_SUB;
    SRING_SUB_REFL; SRING_0]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_ADD = prove
 (`!(r:R sring) n (f:(A->num)->R) g.
        rh_clock_window_series_vanishes r n f /\
        rh_clock_window_series_vanishes r n g
        ==> rh_clock_window_series_vanishes r n
              (sring_add (rh_clock_window_series r) f g)`,
  ASM_SMT_TAC[rh_clock_window_series_vanishes; rh_clock_window_series_coeff;
    RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_add; SRING_ADD_LZERO; SRING_0]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_ZERO = prove
 (`!(r:R sring) (f:(A->num)->R). rh_clock_window_series_vanishes r 0 f`,
  REWRITE_TAC[rh_clock_window_series_vanishes; LT]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_LEFT = prove
 (`!(r:R sring) n (f:(A->num)->R) g.
        rh_clock_window_series_vanishes r n f /\
        g IN sring_carrier(rh_clock_window_series r)
        ==> rh_clock_window_series_vanishes r n
              (sring_mul (rh_clock_window_series r) g f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier;
              IN_ELIM_THM; rh_clock_window_series_vanishes] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL; SRING_SUM_EQ_0;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_NEWTON_CARD_LE;
    rh_clock_window_series_coeff; SRING_MUL_RZERO; SRING_OF_NUM]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_RIGHT = prove
 (`!(r:R sring) n (f:(A->num)->R) g.
        rh_clock_window_series_vanishes r n f /\
        g IN sring_carrier(rh_clock_window_series r)
        ==> rh_clock_window_series_vanishes r n
              (sring_mul (rh_clock_window_series r) f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier;
              IN_ELIM_THM; rh_clock_window_series_vanishes] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL; SRING_SUM_EQ_0;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_NEWTON_CARD_LE;
    rh_clock_window_series_coeff; SRING_MUL_LZERO; SRING_MUL_RZERO; SRING_OF_NUM]);;

let RH_CLOCK_WINDOW_SERIES_VANISHES_ONE = prove
 (`!(r:R sring) (f:(A->num)->R).
        rh_clock_window_series_vanishes r 1 f <=>
        rh_clock_window_series_coeff rh_clock_window_mset_empty f = sring_0 r`,
  ASM_SMT_TAC[rh_clock_window_series_vanishes; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_NEWTON_CARD_EQ_0]);;

let RH_CLOCK_WINDOW_SERIES_EQ_ZERO_OF_VANISHES = prove
 (`!(r:R sring) (f:(A->num)->R).
        f IN sring_carrier(rh_clock_window_series r) /\
        (!n. rh_clock_window_series_vanishes r n f)
        ==> f = sring_0 (rh_clock_window_series r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `rh_clock_window_series (r:R sring):((A->num)->R)sring`
    SRING_0) THEN
  UNDISCH_TAC `(f:(A->num)->R) IN sring_carrier(rh_clock_window_series r)` THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`rh_clock_window_mset_card (s:A->num) + 1`] o
    REWRITE_RULE[rh_clock_window_series_vanishes]) THEN
  ASM_SMT_TAC[rh_clock_window_series_coeff; rh_clock_window_series_zero]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: identities in an sring, proved by expanding the         *)
(* products and normalizing the additive part.                               *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_NEWTON_AN_ATOM = prove
 (`!r x:X. x IN sring_carrier r ==> x = sring_sub r x (sring_0 r)`,
  SIMP_TAC[SRING_SUB_RZERO]);;

let RH_CLOCK_WINDOW_NEWTON_AN_ZERO = prove
 (`!r:X sring. sring_0 r = sring_sub r (sring_0 r) (sring_0 r)`,
  SIMP_TAC[SRING_SUB_REFL; SRING_0]);;

let RH_CLOCK_WINDOW_NEWTON_AN_ADD = prove
 (`!r a b c d:X.
        a IN sring_carrier r /\ b IN sring_carrier r /\
        c IN sring_carrier r /\ d IN sring_carrier r
        ==> sring_add r (sring_sub r a b) (sring_sub r c d) =
            sring_sub r (sring_add r a c) (sring_add r b d)`,
  ASM_SMT_TAC[sring_sub; SRING_NEG_ADD; SRING_ADD_AC; SRING_CLAUSES]);;

let RH_CLOCK_WINDOW_NEWTON_AN_SUB = prove
 (`!r a b c d:X.
        a IN sring_carrier r /\ b IN sring_carrier r /\
        c IN sring_carrier r /\ d IN sring_carrier r
        ==> sring_sub r (sring_sub r a b) (sring_sub r c d) =
            sring_sub r (sring_add r a d) (sring_add r b c)`,
  ASM_SMT_TAC[sring_sub; SRING_NEG_ADD; SRING_NEG_NEG; SRING_ADD_AC;
    SRING_CLAUSES]);;

let RH_CLOCK_WINDOW_NEWTON_AN_EQ = prove
 (`!r a b c d:X.
        a IN sring_carrier r /\ b IN sring_carrier r /\
        c IN sring_carrier r /\ d IN sring_carrier r /\
        sring_add r a d = sring_add r c b
        ==> sring_sub r a b = sring_sub r c d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SRING_EQ_SUB_LADD; SRING_CLAUSES] THEN
  ASM_SMT_TAC[sring_sub; SRING_ADD_AC; SRING_CLAUSES; SRING_ADD_RNEG;
    SRING_ADD_RZERO]);;

let RH_CLOCK_WINDOW_NEWTON_SUBNORM_CONV =
  let dest_ssub tm =
    match tm with
      Comb(Comb(Comb(Const("sring_sub",_),_),a),b) -> a,b
    | _ -> failwith "RH_CLOCK_WINDOW_NEWTON_SUBNORM_CONV" in
  fun memb r ->
    let rec conv tm =
      match tm with
        Comb(Comb(Comb(Const("sring_add",_),r'),a),b) when r' = r ->
          let tha = conv a and thb = conv b in
          let th0 = MK_COMB(AP_TERM (rator(rator tm)) tha,thb) in
          let a1,a2 = dest_ssub(rand(concl tha))
          and b1,b2 = dest_ssub(rand(concl thb)) in
          let th1 = MP (ISPECL [r;a1;a2;b1;b2] RH_CLOCK_WINDOW_NEWTON_AN_ADD)
                       (end_itlist CONJ (map memb [a1;a2;b1;b2])) in
          TRANS th0 th1
      | Comb(Comb(Comb(Const("sring_sub",_),r'),a),b) when r' = r ->
          let tha = conv a and thb = conv b in
          let th0 = MK_COMB(AP_TERM (rator(rator tm)) tha,thb) in
          let a1,a2 = dest_ssub(rand(concl tha))
          and b1,b2 = dest_ssub(rand(concl thb)) in
          let th1 = MP (ISPECL [r;a1;a2;b1;b2] RH_CLOCK_WINDOW_NEWTON_AN_SUB)
                       (end_itlist CONJ (map memb [a1;a2;b1;b2])) in
          TRANS th0 th1
      | Comb(Comb(Const("sring_neg",_),r'),a) when r' = r ->
          let tha = conv a in
          let th0 = AP_TERM (rator tm) tha in
          let a1,a2 = dest_ssub(rand(concl tha)) in
          let th1 = MP (ISPECL [r;a1;a2] SRING_NEG_SUB)
                       (CONJ (memb a1) (memb a2)) in
          TRANS th0 th1
      | Comb(Const("sring_0",_),r') when r' = r ->
          ISPEC r RH_CLOCK_WINDOW_NEWTON_AN_ZERO
      | _ -> MP (ISPECL [r;tm] RH_CLOCK_WINDOW_NEWTON_AN_ATOM) (memb tm) in
    conv;;

let RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC thl =
  ASM (fun ths -> CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss [])
                                             40 ths)) thl;;

let RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC r : tactic =
  fun (asl,w as gl) ->
    let asm = map snd asl in
    let mk_mem tm =
      mk_comb(mk_comb(mk_const("IN",[type_of tm,aty]),tm),
              mk_icomb(mk_const("sring_carrier",[]),r)) in
    let memb tm = SRING_CARRIER_RULE asm (mk_mem tm) in
    let conv = RH_CLOCK_WINDOW_NEWTON_SUBNORM_CONV memb r in
    (CONV_TAC(BINOP_CONV conv) THEN
     MATCH_MP_TAC RH_CLOCK_WINDOW_NEWTON_AN_EQ THEN
     REPEAT CONJ_TAC THEN TRY SRING_CARRIER_TAC THEN
     RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC
       [SRING_ADD_AC; SRING_CLAUSES; SRING_ADD_LZERO; SRING_ADD_RZERO]) gl;;

let RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC =
  RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC
   [SRING_ADD_LDISTRIB; SRING_ADD_RDISTRIB; SRING_SUB_LDISTRIB;
    SRING_SUB_RDISTRIB; SRING_MUL_LNEG; SRING_MUL_RNEG;
    SRING_MUL_LZERO; SRING_MUL_RZERO; SRING_MUL_LID;
    SRING_MUL_RID; SRING_MUL_ASSOC; SRING_CLAUSES];;

let RH_CLOCK_WINDOW_NEWTON_ID_QUAD = prove
 (`!r p q x:X.
        p IN sring_carrier r /\ q IN sring_carrier r /\
        x = sring_add r (sring_add r p q) (sring_1 r)
        ==> sring_sub r
              (sring_mul r (sring_mul r (sring_sub r (sring_1 r) p) x)
                           (sring_sub r (sring_1 r) q))
              (sring_1 r) =
            sring_sub r
              (sring_sub r (sring_mul r (sring_mul r p x) q)
                           (sring_mul r p (sring_sub r x (sring_1 r))))
              (sring_mul r (sring_sub r x (sring_1 r)) q)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC `r:X sring`);;

let RH_CLOCK_WINDOW_NEWTON_ID_LRI = prove
 (`!r f g:X.
        f IN sring_carrier r /\ g IN sring_carrier r /\
        sring_mul r f g = sring_1 r
        ==> sring_mul r (sring_sub r (sring_1 r) f)
                        (sring_sub r (sring_mul r g f) (sring_1 r)) =
            sring_sub r (sring_mul r g f) (sring_1 r)`,
  REPEAT STRIP_TAC THEN RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC `r:X sring`);;

let RH_CLOCK_WINDOW_NEWTON_ID_SANDWICH = prove
 (`!r a e b x y:X.
        a IN sring_carrier r /\ e IN sring_carrier r /\ b IN sring_carrier r /\
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_sub r (sring_mul r (sring_mul r a e) b) (sring_1 r) =
            sring_add r
              (sring_add r
                 (sring_mul r (sring_mul r (sring_sub r a x) e) b)
                 (sring_mul r (sring_mul r x e) (sring_sub r b y)))
              (sring_sub r (sring_mul r (sring_mul r x e) y) (sring_1 r))`,
  REPEAT STRIP_TAC THEN RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC `r:X sring`);;

let RH_CLOCK_WINDOW_NEWTON_ID_ASSOC = prove
 (`!r a b c d e:X.
        a IN sring_carrier r /\ b IN sring_carrier r /\ c IN sring_carrier r /\
        d IN sring_carrier r /\ e IN sring_carrier r
        ==> sring_mul r (sring_mul r (sring_mul r a b) c) (sring_mul r d e) =
            sring_mul r (sring_mul r a (sring_mul r (sring_mul r b c) d)) e`,
  REPEAT STRIP_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC[SRING_MUL_ASSOC; SRING_CLAUSES]);;

let RH_CLOCK_WINDOW_NEWTON_ID_STABLE = prove
 (`!r p x:X.
        p IN sring_carrier r /\ x IN sring_carrier r
        ==> sring_mul r (sring_sub r (sring_1 r) p) x =
            sring_sub r x (sring_mul r p x) /\
            sring_mul r x (sring_sub r (sring_1 r) p) =
            sring_sub r x (sring_mul r x p)`,
  ASM_SMT_TAC[SRING_SUB_LDISTRIB; SRING_SUB_RDISTRIB; SRING_MUL_LID; SRING_MUL_RID;
    SRING_1]);;

let RH_CLOCK_WINDOW_SERIES_EQ_OF_VANISHES = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        f IN sring_carrier(rh_clock_window_series r) /\
        g IN sring_carrier(rh_clock_window_series r) /\
        (!n. rh_clock_window_series_vanishes r n
               (sring_sub (rh_clock_window_series r) f g))
        ==> f = g`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_EQ_ZERO_OF_VANISHES; SRING_SUB_EQ_0;
    SRING_SUB]);;

let RH_CLOCK_WINDOW_SERIES_LEFT_RIGHT_INVERSE = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        f IN sring_carrier(rh_clock_window_series r) /\
        g IN sring_carrier(rh_clock_window_series r) /\
        sring_mul (rh_clock_window_series r) f g =
        sring_1 (rh_clock_window_series r) /\
        rh_clock_window_series_coeff rh_clock_window_mset_empty f = sring_1 r
        ==> sring_mul (rh_clock_window_series r) g f =
            sring_1 (rh_clock_window_series r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EQ_OF_VANISHES THEN
  EXISTS_TAC `r:R sring` THEN
  REPEAT CONJ_TAC THENL [SRING_CARRIER_TAC; SRING_CARRIER_TAC; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[RH_CLOCK_WINDOW_SERIES_VANISHES_ZERO] THEN
  MP_TAC(ISPECL [`rh_clock_window_series (r:R sring):((A->num)->R)sring`;
                 `f:(A->num)->R`; `g:(A->num)->R`]
    RH_CLOCK_WINDOW_NEWTON_ID_LRI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `SUC n = 1 + n`] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_VANISHES_MUL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SRING_CARRIER_TAC; SRING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_VANISHES_ONE; RH_CLOCK_WINDOW_DEF_COEFF_SUB;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE;
    SRING_SUB_REFL; SRING_1]);;

(* ------------------------------------------------------------------------- *)
(* Cuts: vanishing and the splitting identity.                               *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_VANISHES_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u k n (f:(A->num)->C->C->R).
        FINITE c /\
        rh_clock_window_series_vanishes (rh_clock_matrix_sring r c) n f
        ==> rh_clock_window_series_vanishes (rh_clock_matrix_sring r c) n
              (rh_clock_window_cut r c side t u k f)`,
  ASM_SMT_TAC[rh_clock_window_series_vanishes; RH_CLOCK_WINDOW_COEFF_CUT;
    RH_CLOCK_WINDOW_DEF_MASK_SRING_0]);;

let RH_CLOCK_WINDOW_NEWTON_COEFF_ADD = prove
 (`!(rr:R sring) (f:(A->num)->R) g s.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s
              (sring_add (rh_clock_window_series rr) f g) =
            sring_add rr (rh_clock_window_series_coeff s f)
                         (rh_clock_window_series_coeff s g)`,
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_add;
           rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_CUT_FAST_ADD_SLOW = prove
 (`!(r:R sring) (c:C->bool) t u n (f:(A->num)->C->C->R).
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c))
        ==> sring_add (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_cut r c rh_clock_window_side_fast t u n f)
              (rh_clock_window_cut r c rh_clock_window_side_slow t u n f) =
            f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
  EXISTS_TAC `rh_clock_matrix_sring (r:R sring) (c:C->bool)` THEN
  ASM_SIMP_TAC[GSYM RH_CLOCK_WINDOW_SERIES; SRING_ADD;
    RH_CLOCK_WINDOW_CUT_ADDITIVE] THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_NEWTON_COEFF_ADD; RH_CLOCK_WINDOW_COEFF_CUT;
               RH_CLOCK_MATRIX_SRING] THEN
  SUBGOAL_THEN `rh_clock_window_series_coeff s (f:(A->num)->C->C->R) IN
                rh_clock_matrix r c` MP_TAC THENL
   [UNDISCH_TAC `(f:(A->num)->C->C->R) IN sring_carrier
       (rh_clock_window_series (rh_clock_matrix_sring r c))` THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier;
                 IN_ELIM_THM; RH_CLOCK_MATRIX_SRING;
                 rh_clock_window_series_coeff];
    ALL_TAC] THEN
  SPEC_TAC(`rh_clock_window_series_coeff s (f:(A->num)->C->C->R)`,
           `M:C->C->R`) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  ASM_SIMP_TAC[RH_CLOCK_MASK; RH_CLOCK_MATRIX_OPS_IN] THEN
  ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; RH_CLOCK_MASK_APPLY;
    rh_clock_window_side_allows; RH_CLOCK_MATRIX_IN; SRING_ADD_LZERO;
    SRING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The iterates and the factors are series over the matrix sring.            *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_NEWTON_EXPO_IN = prove
 (`!(r:R sring) (c:C->bool) (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  SMT_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_CLOSED;
    RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_ITERATE_CARRIER = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> (!n. FST(rh_clock_window_iterate r c t u TT n) IN
                 sring_carrier
                   (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
                 SND(rh_clock_window_iterate r c t u TT n) IN
                 sring_carrier
                   (rh_clock_window_series (rh_clock_matrix_sring r c))) /\
            rh_clock_window_fast r c t u TT IN
            sring_carrier
              (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_slow r c t u TT IN
            sring_carrier
              (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_window_side_fast`;
                 `t:C->real`; `u:real`; `0`] RH_CLOCK_WINDOW_CUT_ADDITIVE) THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_window_side_slow`;
                 `t:C->real`; `u:real`; `0`] RH_CLOCK_WINDOW_CUT_ADDITIVE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[rh_clock_window_iterate; SRING_CLAUSES;
      RH_CLOCK_WINDOW_NEWTON_EXPO_IN];
    DISCH_TAC] THEN
  REWRITE_TAC[rh_clock_window_fast; rh_clock_window_slow;
              RH_CLOCK_WINDOW_SERIES] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_OF_COEFF THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_clock_window_mset_card (s:A->num)`) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier; IN_ELIM_THM;
    rh_clock_window_series_coeff]);;

(* ------------------------------------------------------------------------- *)
(* Quadratic convergence and the factorization equation.                     *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_NEWTON_COEFF_IN = prove
 (`!(rr:R sring) (f:(A->num)->R) s.
        f IN sring_carrier (rh_clock_window_series rr) /\
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s f IN sring_carrier rr`,
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier; IN_ELIM_THM;
    rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_NEWTON_VANISHES_MONO = prove
 (`!(r:R sring) m n (f:(A->num)->R).
        m <= n /\ rh_clock_window_series_vanishes r n f
        ==> rh_clock_window_series_vanishes r m f`,
  REWRITE_TAC[rh_clock_window_series_vanishes] THEN MESON_TAC[LTE_TRANS]);;

let RH_CLOCK_WINDOW_NEWTON_QUADRATIC = prove
 (`!(r:R sring) n (x:(A->num)->R) p q.
        x IN sring_carrier(rh_clock_window_series r) /\
        p IN sring_carrier(rh_clock_window_series r) /\
        q IN sring_carrier(rh_clock_window_series r) /\
        rh_clock_window_series_vanishes r n
          (sring_sub (rh_clock_window_series r) x
                     (sring_1 (rh_clock_window_series r))) /\
        rh_clock_window_series_vanishes r n p /\
        rh_clock_window_series_vanishes r n q /\
        sring_add (rh_clock_window_series r) p q =
        sring_sub (rh_clock_window_series r) x
                  (sring_1 (rh_clock_window_series r))
        ==> rh_clock_window_series_vanishes r (n + n)
              (sring_sub (rh_clock_window_series r)
                 (sring_mul (rh_clock_window_series r)
                    (sring_mul (rh_clock_window_series r)
                       (sring_sub (rh_clock_window_series r)
                          (sring_1 (rh_clock_window_series r)) p) x)
                    (sring_sub (rh_clock_window_series r)
                       (sring_1 (rh_clock_window_series r)) q))
                 (sring_1 (rh_clock_window_series r)))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_ID_QUAD; SRING_EQ_SUB_LADD; SRING_CLAUSES;
    RH_CLOCK_WINDOW_SERIES_VANISHES_SUB; RH_CLOCK_WINDOW_SERIES_VANISHES_MUL;
    RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_RIGHT]);;

let RH_CLOCK_WINDOW_NEWTON_VANISH_ERROR = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) n.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_series_vanishes (rh_clock_matrix_sring r c)
              (2 EXP n)
              (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                    (sring_mul
                       (rh_clock_window_series (rh_clock_matrix_sring r c))
                       (FST(rh_clock_window_iterate r c t u TT n))
                       (rh_clock_window_series_expo (rh_clock_matrix_sring r c)
                          TT))
                    (SND(rh_clock_window_iterate r c t u TT n)))
                 (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_ITERATE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_NEWTON_EXPO_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_iterate; SRING_MUL_LID; SRING_MUL_RID;
     RH_CLOCK_WINDOW_SERIES_VANISHES_ONE;
     RH_CLOCK_WINDOW_DEF_COEFF_SUB; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
     RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY; RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE;
     SRING_SUB_REFL; SRING_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_iterate] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[EXP; MULT_2] THEN
  RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC[RH_CLOCK_WINDOW_NEWTON_ID_ASSOC;
    SRING_CLAUSES; RH_CLOCK_WINDOW_CUT_ADDITIVE] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_NEWTON_QUADRATIC THEN
  RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC[SRING_CLAUSES; RH_CLOCK_WINDOW_CUT_ADDITIVE;
    RH_CLOCK_WINDOW_SERIES_VANISHES_CUT; RH_CLOCK_WINDOW_CUT_FAST_ADD_SLOW]);;

let RH_CLOCK_WINDOW_NEWTON_STABLE_STEP = prove
 (`!(r:R sring) n (x:(A->num)->R) y p q s.
        x IN sring_carrier(rh_clock_window_series r) /\
        y IN sring_carrier(rh_clock_window_series r) /\
        p IN sring_carrier(rh_clock_window_series r) /\
        q IN sring_carrier(rh_clock_window_series r) /\
        rh_clock_window_series_vanishes r n p /\
        rh_clock_window_series_vanishes r n q /\
        rh_clock_window_multiset s /\ rh_clock_window_mset_card s < n
        ==> rh_clock_window_series_coeff s
              (sring_mul (rh_clock_window_series r)
                 (sring_sub (rh_clock_window_series r)
                    (sring_1 (rh_clock_window_series r)) p) x) =
            rh_clock_window_series_coeff s x /\
            rh_clock_window_series_coeff s
              (sring_mul (rh_clock_window_series r) y
                 (sring_sub (rh_clock_window_series r)
                    (sring_1 (rh_clock_window_series r)) q)) =
            rh_clock_window_series_coeff s y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_NEWTON_ID_STABLE;
               RH_CLOCK_WINDOW_DEF_COEFF_SUB] THENL
   [MP_TAC(SPECL [`r:R sring`; `n:num`; `p:(A->num)->R`; `x:(A->num)->R`]
      RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_RIGHT);
    MP_TAC(SPECL [`r:R sring`; `n:num`; `q:(A->num)->R`; `y:(A->num)->R`]
      RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_LEFT)] THEN
  ASM_SMT_TAC[rh_clock_window_series_vanishes; SRING_SUB_RZERO;
    RH_CLOCK_WINDOW_NEWTON_COEFF_IN]);;

let RH_CLOCK_WINDOW_NEWTON_STABLE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) n s.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        rh_clock_window_multiset s /\ rh_clock_window_mset_card s < 2 EXP n
        ==> rh_clock_window_series_coeff s
              (FST(rh_clock_window_iterate r c t u TT (SUC n))) =
            rh_clock_window_series_coeff s
              (FST(rh_clock_window_iterate r c t u TT n)) /\
            rh_clock_window_series_coeff s
              (SND(rh_clock_window_iterate r c t u TT (SUC n))) =
            rh_clock_window_series_coeff s
              (SND(rh_clock_window_iterate r c t u TT n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_window_iterate] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_NEWTON_STABLE_STEP THEN EXISTS_TAC `2 EXP n` THEN
  RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC[SRING_CLAUSES; RH_CLOCK_WINDOW_CUT_ADDITIVE;
    RH_CLOCK_WINDOW_SERIES_VANISHES_CUT; RH_CLOCK_WINDOW_ITERATE_CARRIER;
    RH_CLOCK_WINDOW_NEWTON_VANISH_ERROR; RH_CLOCK_WINDOW_NEWTON_EXPO_IN]);;

let RH_CLOCK_WINDOW_NEWTON_STABLE_LE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) k l s.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        rh_clock_window_multiset s /\ rh_clock_window_mset_card s < 2 EXP k /\
        k <= l
        ==> rh_clock_window_series_coeff s
              (FST(rh_clock_window_iterate r c t u TT l)) =
            rh_clock_window_series_coeff s
              (FST(rh_clock_window_iterate r c t u TT k)) /\
            rh_clock_window_series_coeff s
              (SND(rh_clock_window_iterate r c t u TT l)) =
            rh_clock_window_series_coeff s
              (SND(rh_clock_window_iterate r c t u TT k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`l:num`,`l:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_STABLE; LTE_TRANS; LE_EXP]]);;

let RH_CLOCK_WINDOW_COEFF_ITERATE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) n s.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        rh_clock_window_multiset s /\ rh_clock_window_mset_card s < 2 EXP n
        ==> rh_clock_window_series_coeff s
              (FST(rh_clock_window_iterate r c t u TT n)) =
            rh_clock_window_series_coeff s (rh_clock_window_fast r c t u TT) /\
            rh_clock_window_series_coeff s
              (SND(rh_clock_window_iterate r c t u TT n)) =
            rh_clock_window_series_coeff s (rh_clock_window_slow r c t u TT)`,
  ASM_SMT_TAC[rh_clock_window_fast; rh_clock_window_slow;
    RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF; RH_CLOCK_WINDOW_NEWTON_STABLE_LE;
    LT_POW2_REFL]);;

let RH_CLOCK_WINDOW_COEFF_FAST_EMPTY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (rh_clock_window_fast r c t u TT) =
            rh_clock_matrix_one r c`,
  SIMP_TAC[rh_clock_window_fast; RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF;
           RH_CLOCK_WINDOW_MULTISET_CLAUSES;
           RH_CLOCK_WINDOW_COEFF_ITERATE_EMPTY]);;

let RH_CLOCK_WINDOW_COEFF_SLOW_EMPTY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (rh_clock_window_slow r c t u TT) =
            rh_clock_matrix_one r c`,
  SIMP_TAC[rh_clock_window_slow; RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF;
           RH_CLOCK_WINDOW_MULTISET_CLAUSES;
           RH_CLOCK_WINDOW_COEFF_ITERATE_EMPTY]);;

let RH_CLOCK_WINDOW_SANDWICH = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_fast r c t u TT)
                 (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))
              (rh_clock_window_slow r c t u TT) =
            sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_ITERATE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_NEWTON_EXPO_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EQ_OF_VANISHES THEN
  EXISTS_TAC `rh_clock_matrix_sring (r:R sring) (c:C->bool)` THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL
   [RH_CLOCK_WINDOW_NEWTON_DEEP_SIMP_TAC[SRING_CLAUSES]; ALL_TAC]) THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_NEWTON_VANISH_ERROR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`;
                 `TT:A->C->C->R`; `n:num`] RH_CLOCK_WINDOW_COEFF_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `X = FST(rh_clock_window_iterate r c t u (TT:A->C->C->R) n)` THEN
  ABBREV_TAC `Y = SND(rh_clock_window_iterate r c t u (TT:A->C->C->R) n)` THEN
  ABBREV_TAC `E = rh_clock_window_series_expo (rh_clock_matrix_sring r c)
                    (TT:A->C->C->R)` THEN
  ABBREV_TAC `FA = rh_clock_window_fast r c t u (TT:A->C->C->R)` THEN
  ABBREV_TAC `SL = rh_clock_window_slow r c t u (TT:A->C->C->R)` THEN
  MP_TAC(ISPECL
   [`rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))
     :((A->num)->C->C->R)sring`;
    `FA:(A->num)->C->C->R`; `E:(A->num)->C->C->R`; `SL:(A->num)->C->C->R`;
    `X:(A->num)->C->C->R`; `Y:(A->num)->C->C->R`]
   RH_CLOCK_WINDOW_NEWTON_ID_SANDWICH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_series_vanishes (rh_clock_matrix_sring r c) n
      (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
         FA (X:(A->num)->C->C->R)) /\
    rh_clock_window_series_vanishes (rh_clock_matrix_sring r c) n
      (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
         SL (Y:(A->num)->C->C->R))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_window_series_vanishes] THEN CONJ_TAC THEN
    X_GEN_TAC `s:A->num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_DEF_COEFF_SUB] THEN
    ASM_SMT_TAC[LT_POW2_REFL; SRING_SUB_REFL;
      RH_CLOCK_WINDOW_NEWTON_COEFF_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_VANISHES_ADD THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_VANISHES_ADD;
     RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_RIGHT;
     RH_CLOCK_WINDOW_SERIES_VANISHES_MUL_LEFT; SRING_CLAUSES];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_VANISHES_MONO; LT_POW2_REFL]]);;
