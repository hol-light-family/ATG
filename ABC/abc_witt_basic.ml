(* ========================================================================= *)
(* Basic identities of truncated Witt vectors (paragraph 2 of the paper):    *)
(* disjoint addition and the decomposition into single slots, Teichmuller    *)
(* multiplication over any ring, pure-slot multiplication in characteristic  *)
(* p, the filtration by vanishing initial slots, the unit criterion and the  *)
(* description of multiplication by p.                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_vec.ml; W stands for abc_witt_w p s r, and    *)
(*   every statement assumes prime p /\ ~(p = 2) where it uses the ring W.   *)
(* - The vector with the single slot i is abc_witt_w_single r s i a (slot j  *)
(*   equal to a when j = i, zero otherwise; i need not be below s).          *)
(* - Characteristic p is ring_char r = p.                                    *)
(* - The ideal of vectors starting at n is the set of carrier elements x     *)
(*   with abc_witt_w_starts r n x, an ideal of W. The products of these      *)
(*   ideals are stated for elements: ABC_WITT_W_STARTS_MUL                   *)
(*   (vectors starting at m and at n have a product starting at m + n) and   *)
(*   ABC_WITT_W_POW_S_EQ_ZERO (the s-th power of a vector with base slot     *)
(*   zero is zero).                                                          *)
(* - Names: ABC_WITT_W_STARTS_0 says that every x starts at 0,               *)
(*   ABC_WITT_W_STARTS_ZERO that the zero vector starts at every n.          *)
(* Priority: num (slot indices).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_vec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Single slots.                                                             *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_single = new_definition
 `abc_witt_w_single (r:A ring) s (i:num) (a:A) =
        \j. if j = i /\ j < s then a else ring_0 r`;;
let ABC_WITT_W_SINGLE_IN_CARRIER = prove
 (`!p s (r:A ring) i a.
        prime p /\ ~(p = 2) /\ a IN ring_carrier r
        ==> abc_witt_w_single r s i a IN ring_carrier(abc_witt_w p s r)`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_w_single; RING_0]);;
let ABC_WITT_W_SLOT_SINGLE = prove
 (`!(r:A ring) s i a j.
        j < s ==> abc_witt_w_single r s i a j = if j = i then a else ring_0 r`,
  SIMP_TAC[abc_witt_w_single]);;

(* ------------------------------------------------------------------------- *)
(* Disjoint addition.                                                        *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_SLOT_ADD_OF_DISJOINT = prove
 (`!p s (r:A ring) x y i.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        (!j. j < s ==> x j = ring_0 r \/ y j = ring_0 r) /\ i < s
        ==> ring_add (abc_witt_w p s r) x y i = ring_add r (x i) (y i)`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  ABC_WITT_W_CARRIER_TAC `y:num->A` THEN ASM_SIMP_TAC[ABC_WITT_W] THEN
  ASM_SMT_TAC[WITT_ADD_POLY_DISJOINT]);;
(* ------------------------------------------------------------------------- *)
(* Auxiliary facts on the full Witt ring of FLT.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_FULL_RING_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; MATCH_MP WITT_RING
    (CONJ (ASSUME `prime p`) (ASSUME `~(p = 2)`))]);;

let ABC_WITT_W_FULL_ITER_V_IN = prove
 (`!p (r:A ring) k x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p r)
        ==> ITER k (witt_verschiebung r) x IN ring_carrier(witt_ring p r)`,
  REPEAT STRIP_TAC THEN ABC_WITT_FULL_RING_TAC THEN
  ASM_SIMP_TAC[WITT_VERSCHIEBUNG_ITER; WITT_RING; IN_ELIM_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);;

let ABC_WITT_W_FULL_ITER_F_IN = prove
 (`!p (r:A ring) k x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p r)
        ==> ITER k (witt_frobenius p r) x IN ring_carrier(witt_ring p r)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ITER; WITT_FROBENIUS_IN_CARRIER]);;

let ABC_WITT_W_FULL_V_MUL = prove
 (`!p (r:A ring) i x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(witt_ring p r) /\ y IN ring_carrier(witt_ring p r)
        ==> ring_mul (witt_ring p r) (ITER i (witt_verschiebung r) x) y =
            ITER i (witt_verschiebung r)
              (ring_mul (witt_ring p r) x (ITER i (witt_frobenius p r) y))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ITER;
    WITT_VERSCHIEBUNG_MUL_FROBENIUS; ABC_WITT_W_FULL_ITER_V_IN;
    WITT_FROBENIUS_IN_CARRIER; ITER_ALT]);;

let ABC_WITT_W_FULL_F_V = prove
 (`!p (r:A ring) x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(witt_ring p r)
        ==> witt_frobenius p r (witt_verschiebung r x) =
            witt_verschiebung r (witt_frobenius p r x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `witt_verschiebung r (x:num->A) IN ring_carrier(witt_ring p r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_FULL_ITER_V_IN; ONE; ITER];
    ALL_TAC] THEN
  ASM_SMT_TAC[WITT_FROBENIUS_CHAR; witt_verschiebung; FUN_EQ_THM; RING_POW_ZERO;
    PRIME_IMP_NZ]);;

let ABC_WITT_W_FULL_F_ITER_V = prove
 (`!p (r:A ring) n x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(witt_ring p r)
        ==> witt_frobenius p r (ITER n (witt_verschiebung r) x) =
            ITER n (witt_verschiebung r) (witt_frobenius p r x)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ITER; ABC_WITT_W_FULL_F_V;
    ABC_WITT_W_FULL_ITER_V_IN]);;

let ABC_WITT_W_FULL_ITER_F_ITER_V = prove
 (`!p (r:A ring) m n x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(witt_ring p r)
        ==> ITER m (witt_frobenius p r) (ITER n (witt_verschiebung r) x) =
            ITER n (witt_verschiebung r) (ITER m (witt_frobenius p r) x)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ITER;
    ABC_WITT_W_FULL_F_ITER_V; ABC_WITT_W_FULL_ITER_F_IN]);;

let ABC_WITT_W_FULL_V_MUL_V = prove
 (`!p (r:A ring) m n a b.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        a IN ring_carrier(witt_ring p r) /\ b IN ring_carrier(witt_ring p r)
        ==> ring_mul (witt_ring p r) (ITER m (witt_verschiebung r) a)
                     (ITER n (witt_verschiebung r) b) =
            ITER (m + n) (witt_verschiebung r)
              (ring_mul (witt_ring p r) (ITER n (witt_frobenius p r) a)
                                        (ITER m (witt_frobenius p r) b))`,
  ASM_SMT_TAC[ABC_WITT_W_FULL_V_MUL; ABC_WITT_W_FULL_ITER_V_IN;
    ABC_WITT_W_FULL_ITER_F_ITER_V; ABC_WITT_W_FULL_ITER_F_IN; RING_MUL_SYM;
    ITER_ADD]);;

let ABC_WITT_W_FULL_ITER_F_TEICH = prove
 (`!p (r:A ring) k a.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ a IN ring_carrier r
        ==> ITER k (witt_frobenius p r) (witt_teichmuller r a) =
            witt_teichmuller r (ring_pow r a (p EXP k))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ITER; EXP] THENL
   [SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_POW; WITT_TEICHMULLER; WITT_FROBENIUS_CHAR; witt_teichmuller;
    FUN_EQ_THM; RING_POW_ZERO; RING_POW_POW; PRIME_IMP_NZ]);;

let ABC_WITT_W_SINGLE_TRUNC = prove
 (`!(r:A ring) s i a.
        abc_witt_w_single r s i a =
        abc_witt_w_trunc r s
          (ITER i (witt_verschiebung r) (witt_teichmuller r a))`,
  ASM_SMT_TAC[abc_witt_w_single; abc_witt_w_trunc; WITT_VERSCHIEBUNG_ITER;
    witt_teichmuller; FUN_EQ_THM; SUB_REFL]);;

let ABC_WITT_W_HOM_FULL = prove
 (`!p s (r:A ring) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(witt_ring p r) /\ y IN ring_carrier(witt_ring p r)
        ==> ring_add (abc_witt_w p s r) (abc_witt_w_trunc r s x)
                     (abc_witt_w_trunc r s y) =
            abc_witt_w_trunc r s (ring_add (witt_ring p r) x y) /\
            ring_mul (abc_witt_w p s r) (abc_witt_w_trunc r s x)
                     (abc_witt_w_trunc r s y) =
            abc_witt_w_trunc r s (ring_mul (witt_ring p r) x y)`,
  ASM_SMT_TAC[ABC_WITT_W_OF_FULL; ring_homomorphism]);;

let ABC_WITT_W_TRUNC_IN_CARRIER_LE = prove
 (`!p s n (r:A ring) x.
        prime p /\ ~(p = 2) /\ n <= s /\ (!j. x j IN ring_carrier r)
        ==> abc_witt_w_trunc r n x IN ring_carrier(abc_witt_w p s r)`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_w_trunc; RING_0]);;

let ABC_WITT_W_SUM_SINGLE = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> ring_sum (abc_witt_w p s r) {j | j < s}
                     (\j. abc_witt_w_single r s j (x j)) = x`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  SUBGOAL_THEN
   `!n. n <= s
        ==> ring_sum (abc_witt_w p s r) {j | j < n}
                     (\j. abc_witt_w_single r s j ((x:num->A) j)) =
            abc_witt_w_trunc r n x`
   (fun th -> MP_TAC(SPEC `s:num` th) THEN
              ASM_SIMP_TAC[LE_REFL; ABC_WITT_W_TRUNC_ID]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; ABC_WITT_W; abc_witt_w_trunc;
      LT];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; FINITE_NUMSEG_LT;
               ABC_WITT_W_SINGLE_IN_CARRIER; IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`; `r:A ring`] THEN
  ASM_SMT_TAC[RING_ADD; ABC_WITT_W_TRUNC_IN_CARRIER_LE;
    ABC_WITT_W_SINGLE_IN_CARRIER; ABC_WITT_W_SLOT_ADD_OF_DISJOINT;
    ABC_WITT_W_SLOT_SINGLE; abc_witt_w_trunc; RING_ADD_RZERO;
    RING_ADD_LZERO; RING_0]);;

let ABC_WITT_W_SLOT_TEICH_MUL = prove
 (`!p s (r:A ring) a x j.
        prime p /\ ~(p = 2) /\ a IN ring_carrier r /\
        x IN ring_carrier(abc_witt_w p s r) /\ j < s
        ==> ring_mul (abc_witt_w p s r) (abc_witt_w_teich r s a) x j =
            ring_mul r (ring_pow r a (p EXP j)) (x j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_WITT_W_TEICH_TRUNC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `witt_teichmuller r (a:A)`;
                 `x:num->A`] ABC_WITT_W_HOM_FULL) THEN
  ASM_SIMP_TAC[WITT_TEICHMULLER; ABC_WITT_W_TRUNC_ID; ABC_WITT_W_IN_FULL;
    WITT_TEICHMULLER_MUL_COEFF; ABC_WITT_W_SLOT_OF_FULL]);;

(* ------------------------------------------------------------------------- *)
(* Pure-slot formulas.                                                       *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_SINGLE_MUL_SINGLE = prove
 (`!p s (r:A ring) i j a b.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul (abc_witt_w p s r) (abc_witt_w_single r s i a)
                     (abc_witt_w_single r s j b) =
            abc_witt_w_single r s (i + j)
              (ring_mul r (ring_pow r a (p EXP j)) (ring_pow r b (p EXP i)))`,
  ASM_SMT_TAC[WITT_TEICHMULLER; ABC_WITT_W_SINGLE_TRUNC; ABC_WITT_W_HOM_FULL;
    ABC_WITT_W_FULL_ITER_V_IN; ABC_WITT_W_FULL_V_MUL_V;
    ABC_WITT_W_FULL_ITER_F_TEICH; RING_POW]);;
(* ------------------------------------------------------------------------- *)
(* Vanishing initial slots.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_W_ADD_LOCAL = prove
 (`!p s (r:A ring) x y x' y' j.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        x' IN ring_carrier(abc_witt_w p s r) /\
        y' IN ring_carrier(abc_witt_w p s r) /\
        (!k. k <= j ==> x k = x' k /\ y k = y' k)
        ==> ring_add (abc_witt_w p s r) x y j =
            ring_add (abc_witt_w p s r) x' y' j`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  ABC_WITT_W_CARRIER_TAC `y:num->A` THEN ASM_SIMP_TAC[ABC_WITT_W] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WITT_ADD_POLY_LOCAL THEN ASM_SIMP_TAC[]);;

let ABC_WITT_W_STARTS_ONE_IFF = prove
 (`!(r:A ring) x. abc_witt_w_starts r 1 x <=> x 0 = ring_0 r`,
  REWRITE_TAC[abc_witt_w_starts; ARITH_RULE `j < 1 <=> j = 0`] THEN
  MESON_TAC[]);;
let ABC_WITT_W_STARTS_0 = prove
 (`!(r:A ring) x. abc_witt_w_starts r 0 x`,
  REWRITE_TAC[abc_witt_w_starts; LT]);;
let ABC_WITT_W_STARTS_ZERO = prove
 (`!p s (r:A ring) n.
        prime p /\ ~(p = 2)
        ==> abc_witt_w_starts r n (ring_0(abc_witt_w p s r))`,
  SIMP_TAC[abc_witt_w_starts; ABC_WITT_W]);;

let ABC_WITT_W_STARTS_EQ_ZERO = prove
 (`!p s (r:A ring) n x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r) /\
        abc_witt_w_starts r n x /\ s <= n
        ==> x = ring_0(abc_witt_w p s r)`,
  ASM_SMT_TAC[abc_witt_w_starts; ABC_WITT_W_EXT; RING_0; ABC_WITT_W]);;
let ABC_WITT_W_STARTS_ADD = prove
 (`!p s (r:A ring) n x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        abc_witt_w_starts r n x /\ abc_witt_w_starts r n y
        ==> abc_witt_w_starts r n (ring_add (abc_witt_w p s r) x y)`,
  ASM_SMT_TAC[abc_witt_w_starts; ABC_WITT_W_ADD_LOCAL; RING_0; ABC_WITT_W;
    RING_ADD_LZERO]);;

let ABC_WITT_W_STARTS_SUM = prove
 (`!p s (r:A ring) n (t:K->bool) f.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t
             ==> f i IN ring_carrier(abc_witt_w p s r) /\
                 abc_witt_w_starts r n (f i))
        ==> abc_witt_w_starts r n (ring_sum (abc_witt_w p s r) t f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_STARTS_ZERO; ABC_WITT_W_STARTS_ADD]);;

let ABC_WITT_W_STARTS_ITER_V = prove
 (`!(r:A ring) m x.
        abc_witt_w_starts r m x
        ==> x = ITER m (witt_verschiebung r) (\k. x (k + m))`,
  ASM_SMT_TAC[abc_witt_w_starts; WITT_VERSCHIEBUNG_ITER; FUN_EQ_THM]);;

let ABC_WITT_W_SHIFT_IN_FULL = prove
 (`!p s (r:A ring) m x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> (\k. x (k + m)) IN ring_carrier(witt_ring p r)`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  ASM_SIMP_TAC[WITT_RING; IN_ELIM_THM]);;

let ABC_WITT_W_STARTS_MUL = prove
 (`!p s (r:A ring) m n x y.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        abc_witt_w_starts r m x /\ abc_witt_w_starts r n y
        ==> abc_witt_w_starts r (m + n) (ring_mul (abc_witt_w p s r) x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_HOM_FULL) THEN
  ASM_SIMP_TAC[ABC_WITT_W_IN_FULL; ABC_WITT_W_TRUNC_ID] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\k. (x:num->A) (k + m)) IN ring_carrier(witt_ring p r) /\
    (\k. (y:num->A) (k + n)) IN ring_carrier(witt_ring p r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_WITT_W_SHIFT_IN_FULL]; ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_W_STARTS_ITER_V; ABC_WITT_W_FULL_V_MUL_V; abc_witt_w_starts;
    abc_witt_w_trunc; WITT_VERSCHIEBUNG_ITER]);;
let ABC_WITT_W_STARTS_POW = prove
 (`!p s (r:A ring) m x k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s r) /\ abc_witt_w_starts r m x
        ==> abc_witt_w_starts r (k * m) (ring_pow (abc_witt_w p s r) x k)`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[MULT_CLAUSES; ring_pow; ABC_WITT_W_STARTS_0; ABC_WITT_W_STARTS_MUL;
    RING_POW]);;

let ABC_WITT_W_POW_S_EQ_ZERO = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        x IN ring_carrier(abc_witt_w p s r) /\ x 0 = ring_0 r
        ==> ring_pow (abc_witt_w p s r) x s = ring_0(abc_witt_w p s r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_STARTS_EQ_ZERO THEN
  EXISTS_TAC `s:num` THEN ASM_SIMP_TAC[RING_POW; LE_REFL] THEN
  MP_TAC(SPECL [`p:num`; `s:num`; `r:A ring`; `1`; `x:num->A`; `s:num`]
    ABC_WITT_W_STARTS_POW) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ABC_WITT_W_STARTS_ONE_IFF]);;

(* ------------------------------------------------------------------------- *)
(* Base slot, units and multiplication by p.                                 *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_BASE_TEICH = prove
 (`!(r:A ring) s a. ~(s = 0) ==> abc_witt_w_teich r s a 0 = a`,
  SIMP_TAC[abc_witt_w_teich]);;
let ABC_WITT_W_IS_UNIT_IFF = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        x IN ring_carrier(abc_witt_w p s r)
        ==> (ring_unit (abc_witt_w p s r) x <=> ring_unit r (x 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_TEICH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = abc_witt_w_teich r s ((x:num->A) 0)` THEN
  SUBGOAL_THEN `ring_unit (abc_witt_w p s r) (t:num->A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `abc_witt_w_teich r s (v:A)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:num->A) IN ring_carrier(abc_witt_w p s r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_nilpotent (abc_witt_w p s (r:A ring))
                   (ring_sub (abc_witt_w p s r) (x:num->A) t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_nilpotent] THEN ASM_SIMP_TAC[RING_SUB] THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_WITT_W_POW_S_EQ_ZERO THEN ASM_SMT_TAC[RING_SUB;
      RING_HOMOMORPHISM_SUB; ABC_WITT_W_BASE_TEICH; RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:num->A) = ring_add (abc_witt_w p s (r:A ring)) (t:num->A)
                          (ring_sub (abc_witt_w p s r) x t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r b (ring_sub r a b) = a`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_NILPOTENT_CLAUSES]);;
let ABC_WITT_W_SLOT_P_MUL = prove
 (`!p s (r:A ring) x i.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s r) /\ i < s
        ==> ring_mul (abc_witt_w p s r) (ring_of_num (abc_witt_w p s r) p) x i =
            if 0 < i then ring_pow r (x (i - 1)) p else ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (abc_witt_w p s r) p =
                abc_witt_w_trunc r s (ring_of_num (witt_ring p (r:A ring)) p)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; ABC_WITT_W_OF_FULL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
                 `ring_of_num (witt_ring p (r:A ring)) p`; `x:num->A`]
    ABC_WITT_W_HOM_FULL) THEN
  ASM_SIMP_TAC[ABC_WITT_W_IN_FULL; ABC_WITT_W_TRUNC_ID; RING_OF_NUM] THEN
  ASM_SMT_TAC[ABC_WITT_W_SLOT_OF_FULL; ABC_WITT_W_IN_FULL;
    WITT_VERSCHIEBUNG_FROBENIUS_CHAR; WITT_FROBENIUS_CHAR; witt_verschiebung]);;
