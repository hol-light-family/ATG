(* ========================================================================= *)
(* The diagonal mask. A Boolean test on five ports (an old label value and   *)
(* a wire endpoint at each of the points a and b, a new label value at c)    *)
(* that accepts on the diagonal exactly when the new label agrees and the    *)
(* wire endpoints agree, priced at p in every ambient layout                 *)
(* (tr_tensor_flat_cap_mask). Encoding the ports by integer vectors with     *)
(* one linear and one quadratic zero-sum constraint and expanding in         *)
(* characters of a finite abelian group, masks on n-fold labels exist        *)
(* eventually at the triangle cost times bits plus any epsilon, per copy     *)
(* (TR_TENSOR_FLAT_CAP_EVENTUALLY_MASK).                                     *)
(*                                                                           *)
(*   tr_tensor_flat_cap_mask a b c Is p test  test is a mask at a, b, c for  *)
(*                                            the labels Is, priced at p     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price_width.ml).                *)
(* - A mask is a test with the predicate tr_tensor_flat_cap_mask, the        *)
(*   conjunction of the diagonal law and the price bound; that a mask        *)
(*   exists is ?test. tr_tensor_flat_cap_mask a b c Is p test. The labels    *)
(*   are a set Is:B->bool of any type; the test is bool-valued and the       *)
(*   diagonal law is stated for labels in Is.                                *)
(* - The price bound quantifies over the layouts L:(real^2)layout and the    *)
(*   port maps h1 u1 h2 v1 g1 : idx -> B with values in Is on the format;    *)
(*   that a port map f sits at the point a is tr_tensor_layout_at L a f; the *)
(*   price bound is tr_tensor_tp dist L TT p with the 0/1 tensor             *)
(*   if ... then Cx(&1) else Cx(&0).                                         *)
(* - TR_TENSOR_FLAT_CAP_EVENTUALLY_MASK: the labels are a finite nonempty    *)
(*   set Is of idx and the n-fold labels are the format ixpow Is n (the      *)
(*   alphabet of the shared label layouts of                                 *)
(*   Tensor/tr_tensor_flat_upgrade.ml, which uses the theorem); eventually   *)
(*   is ?N. !n. N <= n.                                                      *)
(* - The lemmas of its proof: the price of a zero-sum test for the cyclic    *)
(*   groups Z/N (TR_TENSOR_FLAT_CAP_ZERO_SUM_LEMMA, by the roots-of-unity    *)
(*   sum); the group (Z/4m)^k x Z/(k m^2 + 1) enters as the product of its   *)
(*   k + 1 cyclic tests (TR_TENSOR_TP_PROD), which has the same price; the   *)
(*   diagonal law of the code is TR_TENSOR_FLAT_CAP_CODE_DIAG_LEMMA, and a   *)
(*   mask from a code is TR_TENSOR_FLAT_CAP_EXISTS_MASK_LEMMA (the code      *)
(*   vectors are num->num functions, zero from k on).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_flat_cap_mask = new_definition
 `tr_tensor_flat_cap_mask (a:real^2) (b:real^2) (c:real^2) (Is:B->bool)
                          (p:real) (test:B->B->B->B->B->bool) <=>
    (!h u v g. h IN Is /\ u IN Is /\ v IN Is /\ g IN Is
               ==> (test h u h v g <=> g = h /\ u = v)) /\
    (!(L:(real^2)layout) h1 u1 h2 v1 g1.
        (!x. x IN tr_tensor_layout_fmt L
             ==> h1 x IN Is /\ u1 x IN Is /\ h2 x IN Is /\ v1 x IN Is /\
                 g1 x IN Is) /\
        tr_tensor_layout_at L a h1 /\ tr_tensor_layout_at L a u1 /\
        tr_tensor_layout_at L b h2 /\ tr_tensor_layout_at L b v1 /\
        tr_tensor_layout_at L c g1
        ==> tr_tensor_tp dist L
              (\x. if test (h1 x) (u1 x) (h2 x) (v1 x) (g1 x)
                   then Cx(&1) else Cx(&0))
              p)`;;

let TR_TENSOR_FLAT_CAP_DIVIDES_MOD_LEMMA = prove
 (`!N x y z. N divides (x + y + z) <=>
             N divides (x MOD N + y MOD N + z MOD N)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:num`; `N:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  MP_TAC(SPECL [`y:num`; `N:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  MP_TAC(SPECL [`z:num`; `N:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  NUMBER_TAC);;

let TR_TENSOR_FLAT_CAP_CHI_LEMMA = prove
 (`!N j r1 r2 r3.
        cexp(Cx(&2) * Cx pi * ii * Cx(&r1 / &N)) pow j *
        cexp(Cx(&2) * Cx pi * ii * Cx(&r2 / &N)) pow j *
        cexp(Cx(&2) * Cx pi * ii * Cx(&r3 / &N)) pow j =
        cexp(Cx(&2) * Cx pi * ii * Cx(&(r1 + r2 + r3) / &N)) pow j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_POW_MUL; GSYM CEXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; real_div; REAL_ADD_RDISTRIB; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let TR_TENSOR_FLAT_CAP_ZERO_SUM_NUM_LEMMA = prove
 (`!(a:real^2) b c (L:(real^2)layout) N (f:idx->num) g h.
        1 <= N /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h
        ==> tr_tensor_tp dist L
              (\x. if N divides (f x + g x + h x) then Cx(&1) else Cx(&0))
              (tr_tensor_perim3 dist a b c * tr_tensor_bits {j:num | j < N})`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `X = ixnums N` THEN
  ABBREV_TAC `M = tr_tensor_layout_triple (a:real^2) b c X` THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (M:(real^2)layout) SUBSET {a,b,c}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_triple; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
     TR_TENSOR_LAYOUT_SUPP_ATOM; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_local (L:(real^2)layout) M
      (\x. ixpair (Ixn (f x MOD N))
                  (ixpair (Ixn (g x MOD N)) (Ixn (h x MOD N))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    REWRITE_TAC[tr_tensor_layout_triple; tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_LOCAL_ATOM; TR_BASIC_IN_IXNUMS; tr_tensor_layout_at;
      TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC `dec = \z:idx. @r:num. Ixn r = z` THEN
  ABBREV_TAC
   `chi = \j r:num. cexp(Cx(&2) * Cx pi * ii * Cx(&r / &N)) pow j` THEN
  SUBGOAL_THEN
   `!j. tr_tensor_tp dist (M:(real^2)layout)
          (\z. (chi:num->num->complex) j (dec(ixfst z)) *
               chi j (dec(ixfst(ixsnd z))) *
               chi j (dec(ixsnd(ixsnd z)))) (&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
    EXISTS_TAC `&0 + &0 + &0` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_TP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_TP THEN EXISTS_TAC `a:real^2`;
      MATCH_MP_TAC TR_TENSOR_TP_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_TP THENL
       [EXISTS_TAC `b:real^2`; EXISTS_TAC `c:real^2`]] THEN
    ASM_SMT_TAC[tr_tensor_layout_at; tr_tensor_layout_triple; tr_tensor_layout_wire;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`dist:real^2#real^2->real`; `M:(real^2)layout`; `{j:num | j < N}`;
    `\j z. (chi:num->num->complex) j (dec(ixfst z)) *
           chi j (dec(ixfst(ixsnd z))) * chi j (dec(ixsnd(ixsnd z)))`;
    `tr_tensor_perim3 dist (a:real^2) b c`; `&0`] TR_TENSOR_TP_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[TR_TENSOR_WIDTH_SUBSET; TR_TENSOR_WIDTH_TRIANGLE; TR_TENSOR_PSEUDOMETRIC_DIST];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(inv(&N))` o MATCH_MP TR_TENSOR_TP_SMUL) THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_TP_PULL o CONJ th)) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_CONGR)) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN EXPAND_TAC "chi" THEN
  REWRITE_TAC[TR_TENSOR_FLAT_CAP_CHI_LEMMA; VSUM_COMPLEX_ROOT_UNITY] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_DIVIDES_MOD_LEMMA; CX_MUL;
    REAL_MUL_LINV]);;

let TR_TENSOR_FLAT_CAP_ZERO_SUM_LEMMA = prove
 (`!(a:real^2) b c (L:(real^2)layout) N (f:idx->int) g h.
        1 <= N /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h
        ==> tr_tensor_tp dist L
              (\x. if (&N:int) divides (f x + g x + h x)
                   then Cx(&1) else Cx(&0))
              (tr_tensor_perim3 dist a b c * tr_tensor_bits {j:num | j < N})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:real^2`; `b:real^2`; `c:real^2`; `L:(real^2)layout`; `N:num`;
    `\x. num_of_int((f:idx->int) x rem &N)`;
    `\x. num_of_int((g:idx->int) x rem &N)`;
    `\x. num_of_int((h:idx->int) x rem &N)`]
   TR_TENSOR_FLAT_CAP_ZERO_SUM_NUM_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_at];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_CONGR)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((&N:int) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_ADD] THEN
  SUBGOAL_THEN `!y:int. &(num_of_int(y rem &N)) = y rem &N`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`(f:idx->int) x`; `&N:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`(g:idx->int) x`; `&N:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`(h:idx->int) x`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  INTEGER_TAC);;

let TR_TENSOR_FLAT_CAP_CPRODUCT_INDICATOR_LEMMA = prove
 (`!P (s:A->bool).
        FINITE s
        ==> cproduct s (\i. if P i then Cx(&1) else Cx(&0)) =
            if (!i. i IN s ==> P i) then Cx(&1) else Cx(&0)`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND);;

let TR_TENSOR_FLAT_CAP_QUAD_LEMMA = prove
 (`!h u v g:int.
    --h - u + v + g = &0
    ==> --(h pow 2) - &2 * h * u + &2 * h * v + g pow 2 = (g - h) pow 2`,
  CONV_TAC INT_RING);;

let TR_TENSOR_FLAT_CAP_CODE_DIAG_LEMMA = prove
 (`!k m (h:num->num) u v g.
     (!i. i < k ==> h i < m /\ u i < m /\ v i < m /\ g i < m)
     ==> ((!i. i < k ==> (&(4 * m):int) divides
                          ((--(&(h i)) - &(u i)) + &(v i) + &(g i))) /\
          (&(k * m EXP 2 + 1):int) divides
           (isum {i | i < k} (\i. --(&(h i) pow 2) - &2 * &(h i) * &(u i)) +
            isum {i | i < k} (\i. &2 * &(h i) * &(v i)) +
            isum {i | i < k} (\i. &(g i) pow 2))
          <=> (!i. i < k ==> g i = h i /\ u i = v i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i:num. i < k ==> (--(&((h:num->num) i)) - &(u i)) + &(v i) + &(g i):int = &0)
    ==> isum {i:num | i < k} (\i. --(&(h i) pow 2) - &2 * &(h i) * &(u i)) +
        isum {i:num | i < k} (\i. &2 * &(h i) * &(v i)) +
        isum {i:num | i < k} (\i. &(g i) pow 2) =
        isum {i:num | i < k} (\i. (&(g i) - &(h i)) pow 2):int`
  ASSUME_TAC THENL
   [DISCH_TAC THEN SIMP_TAC[GSYM ISUM_ADD; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_FLAT_CAP_QUAD_LEMMA];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:num. i < k ==> (--(&((h:num->num) i)) - &(u i)) + &(v i) + &(g i):int = &0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INT_DIVIDES_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `isum {i:num | i < k} (\i. (&((g:num->num) i) - &((h:num->num) i)) pow 2) = &0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      MATCH_MP_TAC(INT_ARITH
       `&0 <= s:int /\ s < q ==> (abs q <= abs s \/ s = &0 ==> s = &0)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[INT_LE_POW_2];
        ALL_TAC] THEN
      TRANS_TAC INT_LET_TRANS `isum {i:num | i < k} (\i. (&m:int) pow 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[INT_LE_SQUARE_ABS];
        SIMP_TAC[ISUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
        ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(\i:num. (&((g:num->num) i) - &((h:num->num) i)) pow 2):num->int`; `{i:num | i < k}`]
      ISUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; INT_LE_POW_2; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INT_POW_EQ_0];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!i:num. i < k ==> (--(&((h:num->num) i)) - &(u i)) + &(v i) + &(g i):int = &0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_RULE `!x:int. x divides &0`] THEN
    MATCH_MP_TAC(INTEGER_RULE `s = &0 ==> (q:int) divides s`) THEN
    ASM_SMT_TAC[ISUM_EQ_0]]);;

let TR_TENSOR_FLAT_CAP_INDICATOR_MUL_LEMMA = prove
 (`!P Q. (if P then Cx(&1) else Cx(&0)) * (if Q then Cx(&1) else Cx(&0)) =
         (if P /\ Q then Cx(&1) else Cx(&0))`,
  ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]);;

let TR_TENSOR_FLAT_CAP_EXISTS_MASK_LEMMA = prove
 (`!(a:real^2) b c (S:B->bool) k m (E:B->num->num) p.
        1 <= m /\
        (!x. x IN S ==> (!i. i < k ==> E x i < m) /\
                        (!i. k <= i ==> E x i = 0)) /\
        (!x y. x IN S /\ y IN S /\ E x = E y ==> x = y) /\
        tr_tensor_perim3 dist a b c *
          (&k * tr_tensor_bits {j:num | j < 4 * m} +
           tr_tensor_bits {j:num | j < k * m EXP 2 + 1}) <= p
        ==> ?test. tr_tensor_flat_cap_mask a b c S p test`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\h u h' v g.
      (!i. i < k ==> (&(4 * m):int) divides
                       ((--(&((E:B->num->num) h i)) - &(E u i)) +
                        &(E v i) + &(E g i))) /\
      (&(k * m EXP 2 + 1):int) divides
       (isum {i | i < k} (\i. --(&(E h i) pow 2) - &2 * &(E h i) * &(E u i)) +
        isum {i | i < k} (\i. &2 * &(E h' i) * &(E v i)) +
        isum {i | i < k} (\i. &(E g i) pow 2))` THEN
  REWRITE_TAC[tr_tensor_flat_cap_mask] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_CODE_DIAG_LEMMA] THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
  EXISTS_TAC
   `sum {i:num | i < k}
      (\i. tr_tensor_perim3 dist (a:real^2) b c *
           tr_tensor_bits {j:num | j < 4 * m}) +
    tr_tensor_perim3 dist (a:real^2) b c *
    tr_tensor_bits {j:num | j < k * m EXP 2 + 1}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC
   `\x. cproduct {i | i < k}
          (\i. if (&(4 * m):int) divides
                    ((--(&((E:B->num->num) ((h1:idx->B) x) i)) -
                      &(E ((u1:idx->B) x) i)) +
                     &(E ((v1:idx->B) x) i) + &(E ((g1:idx->B) x) i))
               then Cx(&1) else Cx(&0)) *
        (if (&(k * m EXP 2 + 1):int) divides
              (isum {i | i < k} (\i. --(&(E (h1 x) i) pow 2) -
                                     &2 * &(E (h1 x) i) * &(E (u1 x) i)) +
               isum {i | i < k} (\i. &2 * &(E ((h2:idx->B) x) i) *
                                     &(E (v1 x) i)) +
               isum {i | i < k} (\i. &(E (g1 x) i) pow 2))
         then Cx(&1) else Cx(&0))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[TR_TENSOR_FLAT_CAP_CPRODUCT_INDICATOR_LEMMA; FINITE_NUMSEG_LT;
             TR_TENSOR_FLAT_CAP_INDICATOR_MUL_LEMMA; IN_ELIM_THM]] THEN
  MATCH_MP_TAC TR_TENSOR_TP_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_PROD THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_FLAT_CAP_ZERO_SUM_LEMMA THEN
    ASM_SMT_TAC[tr_tensor_layout_at];
    MATCH_MP_TAC TR_TENSOR_FLAT_CAP_ZERO_SUM_LEMMA THEN
    REWRITE_TAC[tr_tensor_layout_at; ARITH_RULE `1 <= k * m EXP 2 + 1`] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[tr_tensor_layout_at]]);;

let TR_TENSOR_FLAT_CAP_BITS_NUMSEG_LEMMA = prove
 (`!N. 1 <= N ==> tr_tensor_bits {j:num | j < N} = log(&N) / log(&2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_bits; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM]) THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_ARITH_LEMMA = prove
 (`!w bb e k q n C.
        &0 <= w /\ &0 <= bb /\ &0 < e /\ &0 <= q /\
        &4 * w * bb < k * e /\
        &2 * w * (C + (k + &2) * bb) <= n * e /\
        q * k <= n
        ==> w * (C + (k + &2) * bb + (k + &2) * q * bb) <= (w * bb + e) * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w * bb) * (q * k) <= (w * bb) * n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * w * bb) * q <= (k * e) * q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(q * k) * e <= n * e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_DIV_LEMMA = prove
 (`!L D K Q q A.
        &0 < L /\ Q <= A + &2 * ((q + &1) * D)
        ==> K * (&2 * L + (q + &1) * D) / L + Q / L <=
            (&2 * K + A / L) + (K + &2) * D / L + (K + &2) * q * D / L`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN
   `((&2 * K + A / L) + (K + &2) * D / L + (K + &2) * q * D / L) -
    (K * (&2 * L + (q + &1) * D) / L + Q / L) =
    (A + &2 * ((q + &1) * D) - Q) / L`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_EVENTUALLY_MASK = prove
 (`!(a:real^2) b c (Is:idx->bool) e.
        FINITE Is /\ ~(Is = {}) /\ &0 < e
        ==> ?N. !n. N <= n
                    ==> ?test. tr_tensor_flat_cap_mask a b c (ixpow Is n)
                                 ((tr_tensor_perim3 dist a b c *
                                   tr_tensor_bits Is + e) * &n)
                                 test`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = CARD(Is:idx->bool)` THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `w = tr_tensor_perim3 dist (a:real^2) b c` THEN
  SUBGOAL_THEN `&0 <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_perim3; DIST_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `bb = tr_tensor_bits (Is:idx->bool)` THEN
  ASSUME_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN
  SUBGOAL_THEN `log(&d) / log(&2) = bb` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_bits];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bb` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; LOG_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w * bb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  MP_TAC(SPEC `e:real` REAL_ARCH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> X_CHOOSE_TAC `k:num` (SPEC `&4 * w * bb + e` th) THEN
                       ASSUME_TAC th) THEN
  ABBREV_TAC `C = &2 * &k + log(&k + &1) / log(&2)` THEN
  UNDISCH_TAC `!y. ?n. y < &n * e` THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num` o SPEC `&2 * w * (C + (&k + &2) * bb)`) THEN
  EXISTS_TAC `N0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ABBREV_TAC `q = n DIV k` THEN
  ABBREV_TAC `m = d EXP (q + 1)` THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`0`; `m:num`; `{j:num | j < m}`; `k:num`; `{i:num | i < k}`]
    HAS_SIZE_FUNSPACE) THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ixpow (Is:idx->bool) n`;
    `{f:num->num | (!x. x IN {i:num | i < k} ==> f x IN {j:num | j < m}) /\
                   (!x. ~(x IN {i:num | i < k}) ==> f x = 0)}`]
   CARD_LE_INJ) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_CARD_IXPOW] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EXP_EXP; LE_EXP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:idx->num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_EXISTS_MASK_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `m:num`; `E:idx->num->num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_BITS_NUMSEG_LEMMA;
               ARITH_RULE `1 <= m ==> 1 <= 4 * m`;
               ARITH_RULE `1 <= k * m EXP 2 + 1`] THEN
  SUBGOAL_THEN `log(&(4 * m)) = &2 * log(&2) + log(&m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MUL; LOG_POW];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `w * (C + (&k + &2) * bb + (&k + &2) * &q * bb)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_OF_NUM_ADD; TR_TENSOR_FLAT_CAP_DIV_LEMMA; REAL_OF_NUM_POW;
      LOG_POW; LOG_MONO_LE_IMP; REAL_OF_NUM_MUL; LOG_MUL; REAL_POW_LT];
    ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_ARITH_LEMMA; REAL_LE_TRANS; REAL_LT_IMP_LE; REAL_LE_RMUL;
      REAL_OF_NUM_MUL]]);;
