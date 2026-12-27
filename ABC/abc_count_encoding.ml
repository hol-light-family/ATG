(* ========================================================================= *)
(* Monomial count and packing violations. With an energy cutoff L from the   *)
(* moment budget, each grid point (a positive-slot monomial of energy at     *)
(* most L) gives at least D minus its weight monomials of exact weight D by  *)
(* distributing base powers (the unknowns, ABC_COUNT_ENC_INPUTS), while all  *)
(* violations of the vanishing conditions over that grid point, for all      *)
(* powers e, are at most 16 x^2 / (eps D), x the deviation of its X-weight   *)
(* from the mean parameter M (ABC_COUNT_VIOLATIONS). Hence fewer conditions  *)
(* than unknowns over a K factor (ABC_COUNT_PACKING).                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_concentration.ml: exponents on the slots     *)
(*   are the m IN abc_count_exps s; the weight of a monomial is              *)
(*   abc_witt_weight; the X base exponent is m (0,0).                        *)
(* - The weights after the power substitution, the two thresholds, the       *)
(*   allowed monomials and the deviation are abc_count_pow_wt p e,           *)
(*   abc_count_target, abc_count_charge, abc_count_input and                 *)
(*   abc_count_deviation (abs of the difference).                            *)
(* - A violation is the predicate abc_count_violation p s eps D L e m: the   *)
(*   typing conjunct m IN abc_count_exps s (needed for the finiteness in     *)
(*   ABC_COUNT_VIOLATIONS and ABC_COUNT_PACKING) followed by four            *)
(*   conditions: 0 < e, the exact weight e D for abc_count_pow_wt p e, the   *)
(*   energy at most L, and the condition on the thresholds.                  *)
(* - The set B of the violations is a finite set of pairs (e,m) of type      *)
(*   num#(num#num->num); the set U of the unknowns is a finite U SUBSET      *)
(*   abc_count_exps s. The logarithm of s is log(&s) (2 <= s is a            *)
(*   hypothesis).                                                            *)
(* - The tails, extensions, marks and rectangles have no constants: the      *)
(*   lemmas ABC_COUNT_ENC_... (base slots, tails and extensions; the         *)
(*   unknowns from the grid; marks and rectangles) write them out.           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_count_concentration.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weights after the power substitution; the thresholds.                     *)
(* ------------------------------------------------------------------------- *)

let abc_count_pow_wt = new_definition
 `abc_count_pow_wt (p:num) (e:num) (v:num#num) =
        if FST v = 0 then abc_witt_wt p v else &e * abc_witt_wt p v`;;

let abc_count_target = new_definition
 `abc_count_target (eps:real) (D:real) = (&1 / &2 - eps / &4) * D`;;

let abc_count_charge = new_definition
 `abc_count_charge (eps:real) (D:real) (e:num) =
        ((&e - &1) / &2 - eps * &e) * D`;;

(* ------------------------------------------------------------------------- *)
(* Allowed monomials and violations.                                         *)
(* ------------------------------------------------------------------------- *)

let abc_count_input = new_definition
 `abc_count_input (p:num) (D:real) (L:real) (m:num#num->num) <=>
        abc_witt_weight (abc_witt_wt p) m = D /\
        abc_witt_weight (abc_witt_energy p) m <= L`;;

let abc_count_violation = new_definition
 `abc_count_violation (p:num) (s:num) (eps:real) (D:real) (L:real) (e:num)
                      (m:num#num->num) <=>
        m IN abc_count_exps s /\
        0 < e /\
        abc_witt_weight (abc_count_pow_wt p e) m = &e * D /\
        abc_witt_weight (abc_witt_energy p) m <= L /\
        (if e = 1
         then abc_witt_weight (abc_count_x_wt p) m < abc_count_target eps D
         else &e * abc_count_target eps D <=
              abc_witt_weight (abc_count_x_wt p) m /\
              &(m (0,0)) < abc_count_charge eps D e)`;;

let abc_count_deviation = new_definition
 `abc_count_deviation (p:num) (M:real) (x:num#num->num) =
        abs(abc_witt_weight (abc_count_x_wt p) x - M)`;;

(* ------------------------------------------------------------------------- *)
(* Base slots, tails and extensions (auxiliary lemmas).                      *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_ENC_SLOT_FINITE = prove
 (`!s. FINITE(abc_count_slot s)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `abc_count_slot s = {x,y | x IN {a | a < 2} /\ y IN {b | b < s}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; abc_count_slot; IN_ELIM_THM;
                PAIR_EQ] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT THEN REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let ABC_COUNT_ENC_EXPS_FINITE = prove
 (`!s m. m IN abc_count_exps s ==> FINITE(monomial_vars m)`,
  REWRITE_TAC[abc_count_exps; IN_ELIM_THM] THEN
  MESON_TAC[FINITE_SUBSET; ABC_COUNT_ENC_SLOT_FINITE]);;

let ABC_COUNT_ENC_WEIGHT = prove
 (`!s w m. m IN abc_count_exps s
           ==> abc_witt_weight w m =
               sum (abc_count_slot s) (\v. &(m v) * w v)`,
  ASM_SIMP_TAC[abc_count_exps; IN_ELIM_THM; ABC_COUNT_TILT_WEIGHT_SUPERSET]);;

let ABC_COUNT_ENC_BASE_IN = prove
 (`!s. ~(s = 0) ==> (0,0) IN abc_count_slot s /\ (1,0) IN abc_count_slot s`,
  REWRITE_TAC[abc_count_slot; IN_ELIM_THM] THEN ARITH_TAC);;

let ABC_COUNT_ENC_EXT_EXPS = prove
 (`!s (x:num#num->num) i j.
        ~(s = 0) /\ x IN abc_count_exps s
        ==> (\v. x v + (if v = (0,0) then i else 0) +
                 (if v = (1,0) then j else 0)) IN abc_count_exps s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_count_exps; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
  X_GEN_TAC `v:num#num` THEN
  MAP_EVERY ASM_CASES_TAC [`v:num#num = (0,0)`; `v:num#num = (1,0)`] THEN
  ASM_SIMP_TAC[ABC_COUNT_ENC_BASE_IN] THEN
  UNDISCH_TAC `monomial_vars x SUBSET abc_count_slot s` THEN
  ASM_SIMP_TAC[SUBSET; monomial_vars; IN_ELIM_THM; ADD_CLAUSES]);;

let ABC_COUNT_ENC_DELTA = prove
 (`!(t:num#num->bool) (w:num#num->real) a i.
        a IN t
        ==> sum t (\v. &(if v = a then i else 0) * w v) = &i * w a`,
  ASM_SMT_TAC[SUM_EQ; SUM_DELTA]);;

let ABC_COUNT_ENC_EXT_WEIGHT = prove
 (`!s (w:num#num->real) (x:num#num->num) i j.
        ~(s = 0) /\ x IN abc_count_exps s
        ==> abc_witt_weight w
              (\v. x v + (if v = (0,0) then i else 0) +
                   (if v = (1,0) then j else 0)) =
            abc_witt_weight w x + &i * w(0,0) + &j * w(1,0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_COUNT_ENC_WEIGHT; ABC_COUNT_ENC_EXT_EXPS] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB] THEN
  SIMP_TAC[SUM_ADD; ABC_COUNT_ENC_SLOT_FINITE] THEN
  ASM_SIMP_TAC[ABC_COUNT_ENC_DELTA; ABC_COUNT_ENC_BASE_IN] THEN
  REAL_ARITH_TAC);;

let ABC_COUNT_ENC_TAIL_EXPS = prove
 (`!s (m:num#num->num).
        m IN abc_count_exps s
        ==> (\v. if SND v = 0 then 0 else m v) IN abc_count_exps s`,
  REWRITE_TAC[abc_count_exps; IN_ELIM_THM; SUBSET; monomial_vars] THEN
  ASM_SMT_TAC[]);;

let ABC_COUNT_ENC_RECONSTRUCT = prove
 (`!s (m:num#num->num).
        m IN abc_count_exps s
        ==> (\v. (if SND v = 0 then 0 else m v) +
                 (if v = (0,0) then m(0,0) else 0) +
                 (if v = (1,0) then m(1,0) else 0)) = m`,
  REWRITE_TAC[abc_count_exps; IN_ELIM_THM; SUBSET; monomial_vars;
              abc_count_slot] THEN
  ASM_SMT_TAC[]);;

let ABC_COUNT_ENC_BASE_WEIGHTS = prove
 (`!p e (a:num). abc_witt_energy p (a,0) = &0 /\
           abc_witt_wt p (a,0) = &1 /\
           abc_count_x_wt p (0,0) = &1 /\ abc_count_x_wt p (1,0) = &0 /\
           abc_count_pow_wt p e (0,0) = &1 /\
           abc_count_pow_wt p e (1,0) = &e`,
  ASM_SMT_TAC[abc_witt_energy; abc_witt_wt; abc_count_x_wt; abc_count_pow_wt;
    real_pow]);;

let ABC_COUNT_ENC_SPLIT = prove
 (`!s (w:num#num->real) (m:num#num->num).
        ~(s = 0) /\ m IN abc_count_exps s
        ==> abc_witt_weight w m =
            abc_witt_weight w (\v. if SND v = 0 then 0 else m v) +
            &(m(0,0)) * w(0,0) + &(m(1,0)) * w(1,0)`,
  ASM_SMT_TAC[ABC_COUNT_ENC_RECONSTRUCT; ABC_COUNT_ENC_EXT_WEIGHT;
    ABC_COUNT_ENC_TAIL_EXPS]);;

let ABC_COUNT_ENC_GRID = prove
 (`!p s D L (x:num#num->num).
        x IN abc_count_grid p s D L
        ==> x IN abc_count_exps s /\ (!a. x(a,0) = 0) /\
            abc_witt_weight (abc_witt_energy p) x <= L`,
  REWRITE_TAC[abc_count_grid; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[abc_count_exps; IN_ELIM_THM] THEN
    TRANS_TAC SUBSET_TRANS `monomial_vars(abc_count_box s D)` THEN
    ASM_SIMP_TAC[MONOMIAL_VARS_DIVISOR] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}` THEN
    REWRITE_TAC[ABC_COUNT_CONC_SUPPORT_BOX; SUBSET; IN_ELIM_THM;
      abc_count_slot] THEN ARITH_TAC;
    ASM_SMT_TAC[monomial_divides; abc_count_box];
    ASM_REWRITE_TAC[]]);;

let ABC_COUNT_ENC_GRID_FINITE = prove
 (`!p s D L. FINITE(abc_count_grid p s D L)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{x:num#num->num | monomial_divides x (abc_count_box s D)}` THEN
  SIMP_TAC[MONOMIAL_FINITE_DIVISORS; abc_count_grid; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET; ABC_COUNT_CONC_SUPPORT_BOX;
    ABC_COUNT_CONC_BOTH_FINITE]);;

let ABC_COUNT_ENC_TAIL_IN_GRID = prove
 (`!p s D eps KK L M (m:num#num->num).
        0 < p /\ ~(s = 0) /\ abc_count_budget p s D eps KK L M /\
        m IN abc_count_exps s /\ abc_witt_weight (abc_witt_energy p) m <= L
        ==> (\v. if SND v = 0 then 0 else m v) IN abc_count_grid p s D L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_witt_weight (abc_witt_energy p)
      (\v. if SND v = 0 then 0 else (m:num#num->num) v) =
    abc_witt_weight (abc_witt_energy p) m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_ENC_SPLIT; ABC_COUNT_ENC_BASE_WEIGHTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_count_grid; IN_ELIM_THM; monomial_divides;
    abc_count_box] THEN
  X_GEN_TAC `v:num#num` THEN
  ASM_CASES_TAC `SND(v:num#num) = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
  ASM_CASES_TAC `v IN abc_count_slot s` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    UNDISCH_TAC `m IN abc_count_exps s` THEN
    REWRITE_TAC[abc_count_exps; IN_ELIM_THM; SUBSET; monomial_vars] THEN
    ASM_MESON_TAC[LE_REFL]] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&1 <= abc_witt_energy p (v:num#num)` ASSUME_TAC THENL
   [REWRITE_TAC[abc_witt_energy; abc_witt_wt] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 = &1 * &1`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&((m:num#num->num) v) * abc_witt_energy p v <=
    abc_witt_weight (abc_witt_energy p) m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COUNT_ENC_WEIGHT] THEN
    MP_TAC(ISPECL [`\u:num#num. &(m u) * abc_witt_energy p u`;
                   `abc_count_slot s`; `v:num#num`] SUM_DELETE) THEN
    ASM_SMT_TAC[ABC_COUNT_ENC_SLOT_FINITE; SUM_POS_LE; REAL_LE_MUL;
      abc_witt_energy; abc_witt_wt; REAL_POW_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [abc_count_budget]) THEN
  MAP_EVERY UNDISCH_TAC
   [`&((m:num#num->num) v) * abc_witt_energy p v <=
     abc_witt_weight (abc_witt_energy p) m`;
    `abc_witt_weight (abc_witt_energy p) (m:num#num->num) <= L`;
    `&1 <= abc_witt_energy p (v:num#num)`] THEN
  MP_TAC(SPEC `(m:num#num->num) v` REAL_POS) THEN
  SPEC_TAC(`abc_witt_energy p (v:num#num)`,`en:real`) THEN
  SPEC_TAC(`&((m:num#num->num) v)`,`mv:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `mv <= mv * en` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= mv * (en - &1) ==> mv <= mv * en`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Unknowns from the grid (internal lemmas).                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_ENC_CARD_DEPENDENT = prove
 (`!(s:A->bool) (n:A->num).
        FINITE s ==> CARD {x,i | x IN s /\ i IN {i | i < n x}} = nsum s n`,
  SIMP_TAC[CARD_PRODUCT_DEPENDENT_NSUM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let ABC_COUNT_ENC_NAT_WEIGHT = prove
 (`!p s (x:num#num->num).
        x IN abc_count_exps s
        ==> &(nsum (abc_count_slot s) (\v. x v * p EXP SND v)) =
            abc_witt_weight (abc_witt_wt p) x`,
  ASM_SIMP_TAC[ABC_COUNT_ENC_WEIGHT; abc_witt_wt; REAL_OF_NUM_MUL;
    REAL_OF_NUM_POW; REAL_OF_NUM_SUM; ABC_COUNT_ENC_SLOT_FINITE]);;

let ABC_COUNT_ENC_INPUTS = prove
 (`!p s D L.
        ~(s = 0)
        ==> ?U. FINITE U /\ U SUBSET abc_count_exps s /\
                (!m. m IN U ==> abc_count_input p (&D) L m) /\
                sum (abc_count_grid p s D L)
                    (\x. &D - abc_witt_weight (abc_witt_wt p) x) <=
                &(CARD U)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = \x:num#num->num. nsum (abc_count_slot s) (\v. x v * p EXP SND v)` THEN
  SUBGOAL_THEN
   `!x. x IN abc_count_exps s
        ==> &(d x) = abc_witt_weight (abc_witt_wt p) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    REWRITE_TAC[ABC_COUNT_ENC_NAT_WEIGHT];
    ALL_TAC] THEN
  ABBREV_TAC
   `pool = {x,i | x IN abc_count_grid p s D L /\
                  i IN {i | i < D - d x}}` THEN
  ABBREV_TAC
   `mk = \q:(num#num->num)#num.
           (\v. FST q v + (if v = (0,0) then SND q else 0) +
                (if v = (1,0) then D - d (FST q) - SND q
                 else 0))` THEN
  SUBGOAL_THEN `FINITE(pool:((num#num->num)#num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pool" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[ABC_COUNT_ENC_GRID_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN pool
        ==> FST q IN abc_count_grid p s D L /\
            SND q < D - d (FST q)`
  ASSUME_TAC THENL
   [EXPAND_TAC "pool" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN pool
        ==> mk q IN abc_count_exps s /\
            (\v. if SND v = 0 then 0 else mk q v) = FST q /\
            mk q (0,0) = SND q /\
            abc_count_input p (&D) L (mk q)`
  (LABEL_TAC "mkf") THENL
   [X_GEN_TAC `q:(num#num->num)#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:(num#num->num)#num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COUNT_ENC_GRID) THEN
    EXPAND_TAC "mk" THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABC_COUNT_ENC_EXT_EXPS THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[PAIR_EQ; ARITH_EQ; ADD_CLAUSES];
      ASM_SIMP_TAC[abc_count_input; ISPEC `s:num` ABC_COUNT_ENC_EXT_WEIGHT;
        ABC_COUNT_ENC_BASE_WEIGHTS; ETA_AX] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q q'. q IN pool /\ q' IN pool /\
           (mk:(num#num->num)#num->num#num->num) q = mk q' ==> q = q'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SMT_TAC[PAIR_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (mk:(num#num->num)#num->num#num->num) pool` THEN
  MP_TAC(ISPECL [`mk:(num#num->num)#num->num#num->num`;
                 `pool:((num#num->num)#num)->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "pool" THEN
  SIMP_TAC[ABC_COUNT_ENC_CARD_DEPENDENT; ABC_COUNT_ENC_GRID_FINITE] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUM; ABC_COUNT_ENC_GRID_FINITE; SUM_LE;
    ABC_COUNT_ENC_GRID]);;

(* ------------------------------------------------------------------------- *)
(* Marks and rectangles (internal lemmas).                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_ENC_INTERVAL = prove
 (`!y. &0 <= y
       ==> FINITE {a | 0 < a /\ &a <= y} /\
           &(CARD {a | 0 < a /\ &a <= y}) <= y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `n:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(SPEC `y:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{a | 0 < a /\ &a <= y} = 1..n` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1]]);;

let ABC_COUNT_ENC_RECT = prove
 (`!c z. &0 < c /\ &0 <= z
         ==> FINITE {x,y | x IN {a | 0 < a /\ &a <= &16 * z / c} /\
                           y IN {b | 0 < b /\ &b <= z}} /\
             c * &(CARD {x,y | x IN {a | 0 < a /\ &a <= &16 * z / c} /\
                               y IN {b | 0 < b /\ &b <= z}})
             <= &16 * z pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `&16 * z / c` ABC_COUNT_ENC_INTERVAL) THEN
  MP_TAC(SPEC `z:real` ABC_COUNT_ENC_INTERVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[FINITE_PRODUCT; CARD_PRODUCT; GSYM REAL_OF_NUM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `c * (&16 * z / c) * z` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL2];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < c` THEN
    CONV_TAC REAL_FIELD]);;

let ABC_COUNT_ENC_MARK_SUB = prove
 (`!p s eps D L e (m:num#num->num).
        abc_count_violation p s eps (&D) L e m /\ ~(e = 1)
        ==> floor(abc_count_charge eps (&D) e) =
            &(@n. floor(abc_count_charge eps (&D) e) = &n) /\
            m(0,0) <= (@n. floor(abc_count_charge eps (&D) e) = &n)`,
  ASM_SMT_TAC[abc_count_violation; FLOOR_POS; FLOOR]);;

let ABC_COUNT_ENC_MARK_INJ = prove
 (`!p s eps D L e (m:num#num->num) m'.
        ~(s = 0) /\
        abc_count_violation p s eps (&D) L e m /\
        abc_count_violation p s eps (&D) L e m' /\
        (\v. if SND v = 0 then 0 else m v) =
        (\v. if SND v = 0 then 0 else m' v) /\
        (if e = 1 then m(0,0)
         else (@n. floor(abc_count_charge eps (&D) e) = &n) - m(0,0)) + 1 =
        (if e = 1 then m'(0,0)
         else (@n. floor(abc_count_charge eps (&D) e) = &n) - m'(0,0)) + 1
        ==> m = m'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(m:num#num->num)(0,0) = m'(0,0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_ENC_MARK_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. (if SND v = 0 then 0 else (m:num#num->num) v) =
        (if SND v = 0 then 0 else m' v)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_count_violation]) THEN
  SUBGOAL_THEN `(m:num#num->num)(1,0) = m'(1,0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&(m(1,0)) * &e = &(m'(1,0)) * &e` MP_TAC THENL
     [ASM_SMT_TAC[ABC_COUNT_ENC_SPLIT; ABC_COUNT_ENC_BASE_WEIGHTS];
      ASM_SIMP_TAC[REAL_EQ_MUL_RCANCEL; REAL_OF_NUM_EQ;
        ARITH_RULE `0 < e ==> ~(e = 0)`]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COUNT_ENC_RECONSTRUCT) THEN
  MP_TAC(ISPECL [`s:num`; `m':num#num->num`] ABC_COUNT_ENC_RECONSTRUCT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let ABC_COUNT_ENC_MARK_BOUND = prove
 (`!p s D eps KK L M e (m:num#num->num).
        ~(s = 0) /\ abc_count_budget p s D eps KK L M /\
        abc_count_violation p s eps (&D) L e m
        ==> &((if e = 1 then m(0,0)
               else (@n. floor(abc_count_charge eps (&D) e) = &n) - m(0,0)) +
              1) + eps * &D * &e / &16
            <= abc_count_deviation p M (\v. if SND v = 0 then 0 else m v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_budget]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_violation]) THEN
  MP_TAC(ISPECL [`s:num`; `abc_count_x_wt p`; `m:num#num->num`]
    ABC_COUNT_ENC_SPLIT) THEN
  ASM_REWRITE_TAC[ABC_COUNT_ENC_BASE_WEIGHTS; REAL_MUL_RID; REAL_MUL_RZERO;
    REAL_ADD_RID; abc_count_deviation] THEN
  ASM_CASES_TAC `e = 1` THENL [ASM_SMT_TAC[abc_count_target]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COUNT_ENC_MARK_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = @n. floor(abc_count_charge eps (&D) e) = &n` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUB] THEN
  UNDISCH_TAC
   `if e = 1
    then abc_witt_weight (abc_count_x_wt p) m < abc_count_target eps (&D)
    else &e * abc_count_target eps (&D) <=
         abc_witt_weight (abc_count_x_wt p) m /\
         &(m (0,0)) < abc_count_charge eps (&D) e` THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&100 <= eps * &D * &e` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `eps * &D` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (a * b) * (c - &1) ==> a * b <= a * b * c`) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_count_charge; abc_count_target; FLOOR]);;

let ABC_COUNT_ENC_MARK_MEM = prove
 (`!p s D eps KK L M e (m:num#num->num).
        ~(s = 0) /\ abc_count_budget p s D eps KK L M /\
        abc_count_violation p s eps (&D) L e m
        ==> e IN {a | 0 < a /\
                      &a <= &16 * abc_count_deviation p M
                                    (\v. if SND v = 0 then 0 else m v) /
                                  (eps * &D)} /\
            (if e = 1 then m(0,0)
             else (@n. floor(abc_count_charge eps (&D) e) = &n) - m(0,0)) + 1
            IN {b | 0 < b /\
                    &b <= abc_count_deviation p M
                            (\v. if SND v = 0 then 0 else m v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_ENC_MARK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_budget]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_violation]) THEN
  ABBREV_TAC
   `z = abc_count_deviation p M
          (\v. if SND v = 0 then 0 else m v)` THEN
  ABBREV_TAC
   `k = (if e = 1 then m(0,0)
         else (@n. floor(abc_count_charge eps (&D) e) = &n) - m(0,0)) + 1` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `&0 < eps * &D` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= eps * &D` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eps * &D * &e` ASSUME_TAC THENL
   [
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN ASM_SMT_TAC[real_div;
      REAL_LE_RDIV_EQ];
    EXPAND_TAC "k" THEN ARITH_TAC;
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cost of all violations.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_VIOLATIONS = prove
 (`!p s D eps KK L M.
        0 < p /\ ~(s = 0) /\ abc_count_budget p s D eps KK L M
        ==> ?B. FINITE B /\
                (!e m. abc_count_violation p s eps (&D) L e m <=> (e,m) IN
                  B) /\
                eps * &D * &(CARD B) <=
                sum (abc_count_grid p s D L)
                    (\x. &16 * abc_count_deviation p M x pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_budget]) THEN
  SUBGOAL_THEN `&0 < eps * &D` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= eps * &D` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `B = {q:num#(num#num->num) |
           abc_count_violation p s eps (&D) L (FST q) (SND q)}` THEN
  ABBREV_TAC
   `rect = \z. {a,b | a IN {a | 0 < a /\ &a <= &16 * z / (eps * &D)} /\
                      b IN {b | 0 < b /\ &b <= z}}` THEN
  ABBREV_TAC
   `codes = {x,y | x IN abc_count_grid p s D L /\
                   y IN (rect:real->(num#num)->bool)
                          (abc_count_deviation p M x)}` THEN
  ABBREV_TAC
   `enc = \q:num#(num#num->num).
            ((\v. if SND v = 0 then 0 else SND q v),
             (FST q,
              (if FST q = 1 then SND q (0,0)
               else (@n. floor(abc_count_charge eps (&D) (FST q)) = &n) -
                    SND q (0,0)) + 1))` THEN
  SUBGOAL_THEN
   `!q. q IN B
        ==> (enc:num#(num#num->num)->(num#num->num)#(num#num)) q IN codes`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num#(num#num->num)` THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    EXPAND_TAC "enc" THEN EXPAND_TAC "codes" THEN EXPAND_TAC "rect" THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_COUNT_ENC_TAIL_IN_GRID THEN
      MAP_EVERY EXISTS_TAC [`eps:real`; `KK:real`; `M:real`] THEN
      UNDISCH_TAC
       `abc_count_violation p s eps (&D) L (FST q)
          (SND q)` THEN
      ASM_SIMP_TAC[abc_count_violation; ETA_AX];
      ASM_SIMP_TAC[ABC_COUNT_ENC_MARK_MEM; ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q q'. q IN B /\ q' IN B /\
           (enc:num#(num#num->num)->(num#num->num)#(num#num)) q = enc q'
           ==> q = q'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    EXPAND_TAC "B" THEN EXPAND_TAC "enc" THEN
    REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `FST(q:num#(num#num->num)) = FST(q':num#(num#num->num))`]) THEN
    ASM_SMT_TAC[ABC_COUNT_ENC_MARK_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. FINITE((rect:real->(num#num)->bool) (abc_count_deviation p M x)) /\
        (eps * &D) * &(CARD(rect (abc_count_deviation p M x))) <=
        &16 * abc_count_deviation p M x pow 2`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_COUNT_ENC_RECT; abc_count_deviation];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(codes:((num#num->num)#(num#num))->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "codes" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[ABC_COUNT_ENC_GRID_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(B:(num#(num#num->num))->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`enc:num#(num#num->num)->(num#num->num)#(num#num)`;
                   `B:(num#(num#num->num))->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `codes:((num#num->num)#(num#num))->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `B:(num#(num#num->num))->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(eps * &D) * &(CARD(codes:((num#num->num)#(num#num))->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
      REAL_OF_NUM_LE] THEN
    MP_TAC(ISPECL [`enc:num#(num#num->num)->(num#num->num)#(num#num)`;
                   `B:(num#(num#num->num))->bool`] CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_SUBSET; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXPAND_TAC "codes" THEN
  ASM_SIMP_TAC[CARD_PRODUCT_DEPENDENT_NSUM; ABC_COUNT_ENC_GRID_FINITE] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUM; ABC_COUNT_ENC_GRID_FINITE; SUM_LMUL; SUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* Fewer conditions than unknowns (packing).                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_PACKING = prove
 (`!p s D eps KK.
        0 < p /\ 2 <= s /\ &0 < eps /\ eps <= &1 / &100 /\ &1 <= KK /\
        &120 * KK <= (eps * log(&s)) pow 2 /\
        s EXP 2 * p EXP (s - 1) <= D
        ==> ?L U B. FINITE U /\ U SUBSET abc_count_exps s /\ FINITE B /\
                    KK * &(CARD B) < &(CARD U) /\
                    (!m. m IN U ==> abc_count_input p (&D) L m) /\
                    (!e m. abc_count_violation p s eps (&D) L e m <=>
                           (e,m) IN B)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_EXISTS_BUDGET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` (X_CHOOSE_TAC `M:real`)) THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= s` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COUNT_ENC_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(num#num->num)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ABC_COUNT_VIOLATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(num#(num#num->num))->bool` STRIP_ASSUME_TAC)
    THEN
  MAP_EVERY EXISTS_TAC
   [`L:real`; `U:(num#num->num)->bool`; `B:(num#(num#num->num))->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_count_budget]) THEN
  SUBGOAL_THEN `&0 < eps * &D` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= eps * &D` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_count_deviation; REAL_POW2_ABS]) THEN
  SUBGOAL_THEN
   `sum (abc_count_grid p s D L)
      (\x. eps * &D * (&D - abc_witt_weight (abc_witt_wt p) x) -
           KK * (&16 * (abc_witt_weight (abc_count_x_wt p) x - M) pow 2)) =
    eps * &D * sum (abc_count_grid p s D L)
                 (\x. &D - abc_witt_weight (abc_witt_wt p) x) -
    KK * sum (abc_count_grid p s D L)
           (\x. &16 * (abc_witt_weight (abc_count_x_wt p) x - M) pow 2)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SIMP_TAC[SUM_SUB; ABC_COUNT_ENC_GRID_FINITE; SUM_LMUL]; ALL_TAC] THEN
  ABBREV_TAC
   `S1 = sum (abc_count_grid p s D L)
           (\x. &D - abc_witt_weight (abc_witt_wt p) x)` THEN
  ABBREV_TAC
   `S2 = sum (abc_count_grid p s D L)
           (\x. &16 * (abc_witt_weight (abc_count_x_wt p) x - M) pow 2)` THEN
  SUBGOAL_THEN
   `(eps * &D) * (KK * &(CARD(B:(num#(num#num->num))->bool))) <
    (eps * &D) * &(CARD(U:(num#num->num)->bool))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `KK * (eps * &D * &(CARD(B:(num#(num#num->num))->bool))) <= KK * S2 /\
      (eps * &D) * S1 <= (eps * &D) * &(CARD(U:(num#num->num)->bool))`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      UNDISCH_TAC `&0 < eps * &D * S1 - KK * S2` THEN REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ]]);;
