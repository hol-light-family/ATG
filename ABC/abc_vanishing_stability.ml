(* ========================================================================= *)
(* Divisibility under translation (section 3.2 of the paper): if f(G^e,Y)    *)
(* has order at least b in the base slot G0, then so has                     *)
(* f(G^e Z + Delta, Y) when the slot j of Delta has weight at least k p^j,   *)
(* k >= e + s - 1 (ABC_VANISHING_STABILITY_TRANSLATION, over any             *)
(* coefficient ring of characteristic p, e prime to p), with the             *)
(* specialization k = e s for 0 < e < p: the stability lemma                 *)
(* (ABC_VANISHING_STABILITY). The proof uses two shears                      *)
(* (ABC/abc_vanishing_shear.ml), nilpotent lifting of e-th roots and the     *)
(* divisibility of a Teichmuller power by G^e.                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_vanishing_statement.ml and ABC/abc_count_pull.ml:  *)
(*   f is in ring_carrier(poly_ring r (abc_count_slot s)); G, Z, Delta, Y    *)
(*   are elements of abc_witt_w p s (poly_ring r (:V)) (Delta is the         *)
(*   variable Dl); the base slot of G is G 0; that the slot j of Delta has   *)
(*   weight at least k p^j is abc_witt_w_low p s r w (&k) Dl; the vector of  *)
(*   the substitution is abc_count_vec2.                                     *)
(* - No constant names the stability lemma: the theorem                      *)
(*   ABC_VANISHING_STABILITY states it in one piece. The theorem is          *)
(*   polymorphic in the type variables A and V and quantifies over the       *)
(*   rings r:A ring. It is cited at the types of the use (INST_TYPE) in      *)
(*   ABC/abc_residual_extract.ml and ABC/abc_vanishing_bounds.ml.            *)
(* - Characteristic p is ring_char r = p, with prime p and ~(s = 0); e       *)
(*   prime to p is ~(p divides e).                                           *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2).       *)
(* - Lemmas: ABC_VANISHING_STABILITY_ROOT (an e-th root of a Witt vector     *)
(*   with base 1, via the exponent p EXP (s - 1) of these vectors, not       *)
(*   Newton iteration), _DVD_TEICH_POWER (via _SUB_POW_DECOMP, no binomial   *)
(*   theorem), _LOW_OF_SHEAR, _Z_ROOT and _SHEAR_DVD, _ON_POWER and          *)
(*   _ON_PRODUCT, _FORMAL_FACTOR and _FORMAL_TRANSLATION, _LOW_WAEVAL,       *)
(*   _SEND_VEC2 and _COMPOSE.                                                *)
(*   The four formal variables g, z, Delta, y are the Witt indices 0, 1, 2,  *)
(*   3 of abc_witt_wx r s over poly_ring r (:num#num) (the vectors put in    *)
(*   for them are given by a conditional on the index); the weight of the    *)
(*   formal statements is abc_count_x_base, to which _FORMAL_TRANSLATION     *)
(*   adds k p^j on the slots (2,j); the exponents of the two shears (in      *)
(*   _Z_ROOT and _SHEAR_DVD) are lambda terms.                               *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_count_pull.ml";;
needs "ABC/abc_vanishing_shear.ml";;
needs "ABC/abc_vanishing_statement.ml";;
needs "ABC/abc_witt_basic.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_STABILITY_MOVE_WEIGHT = prove
 (`!(b:V) (rr:V->num) (v:V->real) (m:V->num).
        FINITE(monomial_vars m)
        ==> abc_witt_weight v (abc_vanishing_shear_move b rr m) =
            abc_witt_weight (\i. v i + &(rr i) * v b) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?t. FINITE(t:V->bool) /\ (b:V) IN t /\ monomial_vars m SUBSET t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial_vars(abc_vanishing_shear_move (b:V) rr m) SUBSET t`
  ASSUME_TAC THENL
   [UNDISCH_TAC `monomial_vars(m:V->num) SUBSET t` THEN
    UNDISCH_TAC `(b:V) IN t` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM;
                abc_vanishing_shear_move] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_WEIGHT_SUPERSET; abc_vanishing_shear_move;
    REAL_ADD_LDISTRIB; SUM_ADD] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  ABBREV_TAC `N = nsum (monomial_vars m) (\j. (m:V->num) j * rr j)` THEN
  SUBGOAL_THEN
   `!x:V. (if x = b then &(m b) * v x + &N * v x else &(m x) * v x) =
                      &(m x) * v x + (if x = b then &N * v b else &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_ADD_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_DELTA; REAL_EQ_ADD_LCANCEL; REAL_MUL_ASSOC;
    SUM_RMUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM] THEN
  AP_TERM_TAC THEN EXPAND_TAC "N" THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN
  ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; MULT_CLAUSES]);;

let ABC_VANISHING_STABILITY_LOW_OF_SHEAR = prove
 (`!(r:A ring) (b:V) (rr:V->num) (w:V->real) (v:V->real) d P.
        ring_polynomial r P /\ (!i. w i = v i + &(rr i) * v b) /\
        abc_witt_low r v d (abc_vanishing_shear_send r b rr P)
        ==> abc_witt_low r w d P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN STRIP_TAC THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abc_vanishing_shear_move (b:V) rr m`) THEN
  ASM_SIMP_TAC[ABC_VANISHING_SHEAR_COEFF_MOVE_SEND] THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:V->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_VANISHING_STABILITY_MOVE_WEIGHT] THEN
  SUBGOAL_THEN `(\i:V. v i + &(rr i) * v b) = w` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; REWRITE_TAC[]]);;

let ABC_VANISHING_STABILITY_SEND_WAEVAL = prove
 (`!(r:A ring) (b:V) rr (x:W->num->(V->num)->A) f.
        ring_polynomial r f /\ (!i j. x i j IN ring_carrier(poly_ring r (:V)))
        ==> abc_vanishing_shear_send r b rr
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x f) =
            abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
              (\i. abc_vanishing_shear_send r b rr o x i) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring r (:V):((V->num)->A)ring`;
                 `r:A ring`; `poly_ring r (:V):((V->num)->A)ring`;
                 `poly_const r:A->(V->num)->A`; `poly_const r:A->(V->num)->A`;
                 `abc_vanishing_shear_send (r:A ring) (b:V) rr`; `I:A->A`;
                 `x:W->num->(V->num)->A`; `f:(W#num->num)->A`]
         ABC_WITT_RING_HOM_WAEVAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_I;
               ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM;
               ABC_VANISHING_SHEAR_SEND_C; I_THM; I_O_ID]);;

let ABC_VANISHING_STABILITY_MAP_WX_SAME = prove
 (`!(r:A ring) s (b:V#num) rr (i:V).
        (!j. rr(i,j) = 0)
        ==> abc_vanishing_shear_send r b rr o abc_witt_wx r s i =
            abc_witt_wx r s i`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; abc_witt_wx; ABC_VANISHING_SHEAR_SEND_X;
    POLY_POW; POLY_MUL_LID; RING_POLYNOMIAL_VAR;
    RING_POLYNOMIAL_IMP_POWERSERIES; ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM;
    RING_HOMOMORPHISM_0; POLY_RING_CLAUSES]);;

let ABC_VANISHING_STABILITY_GEOM = prove
 (`!(R:B ring) (S:C ring) phi y n.
        ring_homomorphism(R,S) phi /\ y IN ring_carrier R /\
        phi y = ring_1 S
        ==> ?q. q IN ring_carrier R /\
                ring_sub R (ring_pow R y n) (ring_1 R) =
                ring_mul R (ring_sub R y (ring_1 R)) q /\
                phi q = ring_of_num S n`,
  let lemma = RING_RULE
   `!R (y:B) q z.
      ring_sub R z (ring_1 R) = ring_mul R (ring_sub R y (ring_1 R)) q
      ==> ring_sub R (ring_mul R y z) (ring_1 R) =
          ring_mul R (ring_sub R y (ring_1 R))
                     (ring_add R (ring_mul R y q) (ring_1 R))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[ring_pow; RING_SUB_REFL; RING_MUL_RZERO; RING_SUB; RING_1;
      RING_OF_NUM_0; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add R (ring_mul R y q) (ring_1 R):B` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`R:B ring`; `y:B`; `q:B`; `ring_pow R (y:B) n`] lemma) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_1; RING_MUL; RING_MUL_LID; RING_OF_NUM; RING_OF_NUM_ADD;
        RING_OF_NUM_1]]);;

let ABC_VANISHING_STABILITY_POW_P_STARTS = prove
 (`!p s (r:A ring) x t.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        x IN ring_carrier(abc_witt_w p s r) /\ x 0 = ring_1 r
        ==> abc_witt_w_starts r (t + 1)
              (ring_sub (abc_witt_w p s r)
                 (ring_pow (abc_witt_w p s r) x (p EXP t))
                 (ring_1 (abc_witt_w p s r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`t:num`,`t:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_STARTS_ONE_IFF; RING_1; RING_HOMOMORPHISM_SUB;
      ABC_WITT_W_SLOT_ONE; RING_SUB_REFL; ABC_WITT_W_BASE; RING_POW;
        RING_HOMOMORPHISM_POW; RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_POW_POW; EXP; ABC_VANISHING_STABILITY_GEOM;
    ABC_WITT_W_STARTS_MUL; RING_SUB; RING_1; ABC_WITT_W_STARTS_ONE_IFF;
    RING_OF_NUM_EQ_0; DIVIDES_REFL; ABC_WITT_W_BASE; RING_POW;
      RING_HOMOMORPHISM_POW; RING_POW_ONE]);;

let ABC_VANISHING_STABILITY_ROOT = prove
 (`!p s (r:A ring) e x.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        ~(p divides e) /\
        x IN ring_carrier(abc_witt_w p s r) /\ x 0 = ring_1 r
        ==> ?u. u IN ring_carrier(abc_witt_w p s r) /\
                ring_pow (abc_witt_w p s r) u e = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (abc_witt_w p s (r:A ring)) (x:num->A) (p EXP (s - 1)) =
    ring_1 (abc_witt_w p s r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_VANISHING_STABILITY_POW_P_STARTS; ABC_WITT_W_STARTS_EQ_ZERO;
     RING_SUB; RING_POW; RING_1; LE_REFL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:num`; `p EXP (s - 1)`] BEZOUT_GCD_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `gcd(e,p EXP (s - 1)) = 1` SUBST1_TAC THENL
   [ASM_SMT_TAC[COPRIME_GCD; COPRIME_REXP; COPRIME_SYM; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_TAC `c:num`)) THEN
  EXISTS_TAC `ring_pow (abc_witt_w p s (r:A ring)) (x:num->A) a` THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
  SUBGOAL_THEN `a * e = p EXP (s - 1) * c + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_POW_1;
    RING_MUL_LID]);;

let ABC_VANISHING_STABILITY_SUB_POW_DECOMP = prove
 (`!(R:B ring) x d k m n.
        x IN ring_carrier R /\ d IN ring_carrier R /\ n + m <= k + 1
        ==> ?a b. a IN ring_carrier R /\ b IN ring_carrier R /\
                  ring_pow R (ring_sub R x d) k =
                  ring_add R (ring_mul R (ring_pow R x m) a)
                             (ring_mul R (ring_pow R d n) b)`,
  let lemma = REWRITE_RULE[IMP_IMP] (RING_RULE
   `!R (x:B) d x' d' z a1 b1 a2 b2.
      z = ring_add R (ring_mul R (ring_mul R x x') a1) (ring_mul R d' b1) /\
      z = ring_add R (ring_mul R x' a2) (ring_mul R (ring_mul R d d') b2)
      ==> ring_mul R (ring_sub R x d) z =
          ring_add R (ring_mul R (ring_mul R x x')
                                 (ring_sub R a2 (ring_mul R d a1)))
                     (ring_mul R (ring_mul R d d')
                                 (ring_sub R (ring_mul R x b2) b1))`) in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `m = 0 \/ n = 0` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[ring_pow; RING_0; RING_POW; RING_MUL_RID;
      RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_SMT_TAC[RING_POW_0; RING_0; RING_MUL_LID; RING_MUL_RZERO;
      RING_ADD_RZERO; RING_POW; RING_SUB];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[RING_POW_0; RING_0; RING_MUL_LID; RING_MUL_RZERO;
      RING_ADD_LZERO; RING_POW; RING_SUB];
    ALL_TAC] THEN
  UNDISCH_TAC `~(m = 0)` THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `!m. ~(m = 0) ==> ?m'. m = SUC m'`)) THEN
  UNDISCH_TAC `~(n = 0)` THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `!n. ~(n = 0) ==> ?n'. n = SUC n'`)) THEN
  SUBGOAL_THEN `ring_pow R (x:B) m' IN ring_carrier R /\
                ring_pow R (d:B) n' IN ring_carrier R /\
                ring_pow R (ring_sub R x d) k:B IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUB]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`SUC m'`; `n':num`] th) THEN
    MP_TAC(SPECL [`m':num`; `SUC n'`] th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:B` (X_CHOOSE_THEN `b2:B` STRIP_ASSUME_TAC)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:B` (X_CHOOSE_THEN `b1:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub R a2 (ring_mul R d a1):B`;
    `ring_sub R (ring_mul R x b2) b1:B`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_pow]) THEN
  REWRITE_TAC[ring_pow] THEN
  MATCH_MP_TAC lemma THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let ABC_VANISHING_STABILITY_DVD_TEICH_POWER = prove
 (`!p s (r:A ring) G e k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        G IN ring_carrier(abc_witt_w p s r) /\ s + e <= k + 1
        ==> ?v. v IN ring_carrier(abc_witt_w p s r) /\
                ring_pow (abc_witt_w p s r) (abc_witt_w_teich r s (G 0)) k =
                ring_mul (abc_witt_w p s r)
                         (ring_pow (abc_witt_w p s r) G e) v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_witt_w_teich r s ((G:num->A) 0) IN ring_carrier(abc_witt_w p s r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_TEICH; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `t = abc_witt_w_teich r s ((G:num->A) 0)` THEN
  ABBREV_TAC `d = ring_sub (abc_witt_w p s r) G (t:num->A)` THEN
  SUBGOAL_THEN
   `ring_pow (abc_witt_w p s r) (d:num->A) s = ring_0(abc_witt_w p s r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_WITT_W_POW_S_EQ_ZERO THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "d" THEN
    MP_TAC(SPEC_ALL ABC_WITT_W_BASE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    DISCH_THEN(MP_TAC o SPECL [`G:num->A`; `t:num->A`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "t" THEN ASM_SMT_TAC[ABC_WITT_W_BASE_TEICH; RING_SUB_REFL;
      ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = ring_sub (abc_witt_w p s r) G (d:num->A)` SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN
    MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`; `G:num->A`; `t:num->A`]
      (RING_RULE `!R (x:B) y. ring_sub R x (ring_sub R x y) = y`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_VANISHING_STABILITY_SUB_POW_DECOMP; RING_MUL_LZERO;
    RING_ADD_RZERO; RING_MUL; RING_POW; RING_SUB]);;

let ABC_VANISHING_STABILITY_TEICH_POW = prove
 (`!p s (r:A ring) a n.
        prime p /\ ~(p = 2) /\ a IN ring_carrier r
        ==> ring_pow (abc_witt_w p s r) (abc_witt_w_teich r s a) n =
            abc_witt_w_teich r s (ring_pow r a n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; RING_POW; ABC_WITT_W_TEICH]);;

let ABC_VANISHING_STABILITY_Z_ROOT = prove
 (`!p s (r:A ring) e.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\ ~(p divides e)
        ==> ?v. v IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
                abc_vanishing_shear_send r (1,0)
                  (\v:num#num. if FST v = 1
                               then if SND v = 0 then e - 1
                                    else e * p EXP (SND v)
                               else 0) o abc_witt_wx r s 1 =
                ring_pow (abc_witt_w p s (poly_ring r (:num#num))) v e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `U = abc_witt_w_mk (poly_ring r (:num#num)) s
          (\j. if j = 0 then poly_1 r else poly_var (r:A ring) (1,j))` THEN
  SUBGOAL_THEN
   `(U:num->(num#num->num)->A) IN
    ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
    U 0 = ring_1(poly_ring r (:num#num)) /\
    (!j. j < s ==> U j = if j = 0 then ring_1(poly_ring r (:num#num))
                         else poly_var r (1,j))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SMT_TAC[ABC_WITT_W_MK; POLY_VAR_UNIV; RING_1;
     POLY_RING_CLAUSES; ABC_WITT_W_SLOT_MK];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `e:num`; `U:num->(num#num->num)->A`]
         ABC_VANISHING_STABILITY_ROOT) THEN
  ASM_REWRITE_TAC[RING_CHAR_POLY_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->(num#num->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
      (abc_witt_w_teich (poly_ring r (:num#num)) s (poly_var (r:A ring) (1,0)))
      (u:num->(num#num->num)->A)` THEN
  ASM_SIMP_TAC[RING_MUL; POLY_VAR_UNIV; RING_MUL_POW;
               ABC_VANISHING_STABILITY_TEICH_POW; ABC_WITT_W_TEICH] THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_VAR_UNIV; ABC_WITT_W_TEICH] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_MAP_IN_CARRIER;
      ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM; ABC_WITT_WX_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_W_SLOT_TEICH_MUL; RING_POW; POLY_VAR_UNIV; o_THM;
    ABC_WITT_SLOT_WX; ABC_VANISHING_SHEAR_SEND_X; POLY_POW_ALT;
    GSYM(ISPECL [`r:A ring`; `(:num#num)`] (el 6 (CONJUNCTS
    POLY_RING_CLAUSES)))] THEN
  ASM_SMT_TAC[RING_POW_POW; POLY_VAR_UNIV; EXP; DIVIDES_0;
    ring_pow; RING_MUL_RID; RING_POW; RING_MUL_SYM]);;

let ABC_VANISHING_STABILITY_SHEAR_DVD = prove
 (`!p s (r:A ring) e k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\ s + e <= k + 1
        ==> ?v. v IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
                abc_vanishing_shear_send r (0,0)
                  (\v:num#num. if FST v = 2 then k * p EXP (SND v) else 0) o
                abc_witt_wx r s 2 =
                ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
                  (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                            (abc_witt_wx r s 0) e) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `abc_witt_wx (r:A ring) s 0`; `e:num`; `k:num`]
         ABC_VANISHING_STABILITY_DVD_TEICH_POWER) THEN
  ASM_SIMP_TAC[RING_CHAR_POLY_RING; ABC_WITT_WX_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->(num#num->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
                (a:num->(num#num->num)->A) (abc_witt_wx r s 2)` THEN
  ASM_SIMP_TAC[RING_MUL; ABC_WITT_WX_IN_CARRIER; RING_MUL_ASSOC; RING_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABC_WITT_BASE_WX; ABC_VANISHING_STABILITY_TEICH_POW;
    POLY_VAR_UNIV] THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`]
    ABC_WITT_W_TEICH) THEN
  ASM_SMT_TAC[RING_MUL; RING_POW; POLY_VAR_UNIV; ABC_WITT_WX_IN_CARRIER;
    ABC_WITT_W_MAP_IN_CARRIER; ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM;
    ABC_WITT_W_SLOT_TEICH_MUL; o_THM; ABC_WITT_SLOT_WX;
    ABC_VANISHING_SHEAR_SEND_X; POLY_RING_CLAUSES; RING_POW_POW]);;

let ABC_VANISHING_STABILITY_LOW_WAEVAL = prove
 (`!(r:A ring) (x:W->num->(V->num)->A) (u:W#num->real) (w:V->real) d f.
        ring_polynomial r f /\ abc_witt_low r u d f /\
        (!i j. x i j IN ring_carrier(poly_ring r (:V))) /\
        (!i j. abc_witt_low r w (u(i,j)) (x i j))
        ==> abc_witt_low r w d
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x f)`,
  ASM_SMT_TAC[abc_witt_waeval; ABC_WITT_LOW_EVAL2_HOM;
    RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_LOW_C]);;

let ABC_VANISHING_STABILITY_VEC2_IN = prove
 (`!p s (a:B ring) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s a) /\
        y IN ring_carrier(abc_witt_w p s a)
        ==> (!i. abc_count_vec2 x y i IN ring_carrier(abc_witt_w p s a)) /\
            (!i j. abc_count_vec2 x y i j IN ring_carrier a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[abc_count_vec2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER]]);;

let ABC_VANISHING_STABILITY_ON_POWER = prove
 (`!p s e (r:A ring) (w:V->real) b f G Y.
        prime p /\ ~(p = 2) /\ (!i. &0 <= w i) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f) /\
        G IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_low r w (&1) (G 0)
        ==> abc_witt_low r w b
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
                 (abc_count_vec2
                    (ring_pow (abc_witt_w p s (poly_ring r (:V))) G e) Y) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:V)`;
                 `G:num->(V->num)->A`; `Y:num->(V->num)->A`]
         ABC_VANISHING_STABILITY_VEC2_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `abc_count_vec2 (G:num->(V->num)->A) Y`; `e:num`;
                 `f:(num#num->num)->A`]
         ABC_COUNT_WAEVAL_POW_X) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; abc_count_vec2;
    ARITH_RULE `~(1 = 0)`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ABC_VANISHING_STABILITY_LOW_WAEVAL THEN
  EXISTS_TAC `abc_count_x_base` THEN
  ASM_SIMP_TAC[REWRITE_RULE[abc_count_vec2]
     (ASSUME `!i j. abc_count_vec2 (G:num->(V->num)->A) Y i j IN
                    ring_carrier(poly_ring r (:V))`)] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ABC_COUNT_POW_X_SLOT) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_count_x_base; ABC_WITT_LOW_ANY]);;

let ABC_VANISHING_STABILITY_COMPOSE = prove
 (`!p s (r:A ring) (x:num->num->(V->num)->A) a b f.
        prime p /\ ~(p = 2) /\ ring_polynomial r f /\
        (!i j. x i j IN ring_carrier(poly_ring r (:V))) /\
        a IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
        b IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num)))
        ==> abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
                 (abc_count_vec2 a b) f) =
            abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
              (abc_count_vec2
                 (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x o a)
                 (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x o b))
              f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `a:num->(num#num->num)->A`; `b:num->(num#num->num)->A`]
         ABC_VANISHING_STABILITY_VEC2_IN) THEN
  ASM_SMT_TAC[ABC_COUNT_PULL_GEN_EVAL; RING_HOMOMORPHISM_POLY_CONST;
    ABC_WITT_WAEVAL_CONGR; abc_count_vec2]);;

let ABC_VANISHING_STABILITY_SEND_VEC2 = prove
 (`!p s (r:A ring) (b:num#num) rr a c f.
        prime p /\ ~(p = 2) /\ ring_polynomial r f /\
        a IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
        c IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num)))
        ==> abc_vanishing_shear_send r b rr
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
                 (abc_count_vec2 a c) f) =
            abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
              (abc_count_vec2 (abc_vanishing_shear_send r b rr o a)
                              (abc_vanishing_shear_send r b rr o c)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `a:num->(num#num->num)->A`; `c:num->(num#num->num)->A`]
         ABC_VANISHING_STABILITY_VEC2_IN) THEN
  ASM_SMT_TAC[ABC_VANISHING_STABILITY_SEND_WAEVAL; ABC_WITT_WAEVAL_CONGR;
    abc_count_vec2]);;

let ABC_VANISHING_STABILITY_WAEVAL_POLY = prove
 (`!(r:A ring) (x:W->num->(V->num)->A) f.
        ring_polynomial r
          (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x f)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `x:W->num->(V->num)->A`; `f:(W#num->num)->A`]
         ABC_WITT_WAEVAL_IN_CARRIER) THEN
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]);;

let ABC_VANISHING_STABILITY_W_MAP_OPS = prove
 (`!(R:B ring) (S:C ring) h.
        ring_homomorphism(R,S) h
        ==> !p s. prime p /\ ~(p = 2)
                  ==> (!x y. x IN ring_carrier(abc_witt_w p s R) /\
                             y IN ring_carrier(abc_witt_w p s R)
                             ==> h o ring_add (abc_witt_w p s R) x y =
                                 ring_add (abc_witt_w p s S) (h o x) (h o y)) /\
                      (!x y. x IN ring_carrier(abc_witt_w p s R) /\
                             y IN ring_carrier(abc_witt_w p s R)
                             ==> h o ring_mul (abc_witt_w p s R) x y =
                                 ring_mul (abc_witt_w p s S) (h o x) (h o y)) /\
                      (!x n. x IN ring_carrier(abc_witt_w p s R)
                             ==> h o ring_pow (abc_witt_w p s R) x n =
                                 ring_pow (abc_witt_w p s S) (h o x) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `R:B ring`; `S:C ring`; `h:B->C`]
    ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_POW]);;

let ABC_VANISHING_STABILITY_FORMAL_FACTOR = prove
 (`!p s e (r:A ring) b f.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        ~(p divides e) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f)
        ==> abc_witt_low r abc_count_x_base b
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
                 (abc_count_vec2
                    (ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
                       (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                          (abc_witt_wx r s 0) e)
                       (abc_witt_wx r s 1))
                    (abc_witt_wx r s 3)) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_POLY_RING_CARRIER]) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_WX_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_VANISHING_STABILITY_Z_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->(num#num->num)->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ABC_VANISHING_STABILITY_LOW_OF_SHEAR THEN
  MAP_EVERY EXISTS_TAC
   [`(1,0)`;
    `\v:num#num. if FST v = 1
                 then if SND v = 0 then e - 1 else e * p EXP (SND v)
                 else 0`;
    `abc_count_x_base`] THEN
  REWRITE_TAC[ABC_VANISHING_STABILITY_WAEVAL_POLY] THEN CONJ_TAC THENL
   [REWRITE_TAC[abc_count_x_base; PAIR_EQ; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `rz = \v:num#num. if FST v = 1
                               then if SND v = 0 then e - 1
                                    else e * p EXP (SND v)
                               else 0` THEN
  SUBGOAL_THEN `!i. ~(i = 1) ==> (!j. (rz:num#num->num)(i,j) = 0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rz" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `(1,0)`; `rz:num#num->num`]
    ABC_VANISHING_STABILITY_SEND_VEC2) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL; RING_POW;
    MATCH_MP ABC_VANISHING_STABILITY_W_MAP_OPS
     (SPEC_ALL ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM);
    ABC_VANISHING_STABILITY_MAP_WX_SAME; ARITH_RULE `~(0 = 1)`;
    ARITH_RULE `~(3 = 1)`]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
  MATCH_MP_TAC ABC_VANISHING_STABILITY_ON_POWER THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[abc_count_x_base];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`]
    ABC_WITT_W_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
  ASM_SIMP_TAC[ABC_WITT_BASE_WX; POLY_RING_CLAUSES] THEN
  MATCH_MP_TAC ABC_WITT_LOW_MUL_RIGHT THEN
  REWRITE_TAC[RING_POLYNOMIAL_VAR] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                   `v:num->(num#num->num)->A`; `0`]
       ABC_WITT_W_SLOT_IN_CARRIER) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ASM_SMT_TAC[ABC_WITT_LOW_X; abc_count_x_base];
    ASM_SMT_TAC[abc_count_x_base]]);;

let ABC_VANISHING_STABILITY_SPECIALIZE = prove
 (`!p s (r:A ring) (x:num->num->(V->num)->A).
        prime p /\ ~(p = 2) /\
        (!i. x i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))))
        ==> ring_homomorphism(poly_ring r (:num#num),poly_ring r (:V))
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x) /\
            (!i. abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x o
                 abc_witt_wx r s i = x i) /\
            (!u w b a f.
                ring_polynomial r f /\
                a IN ring_carrier(abc_witt_w p s (poly_ring r (:num#num))) /\
                (!i j. abc_witt_low r w (u(i,j)) (x i j)) /\
                abc_witt_low r u b
                  (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
                     (abc_count_vec2 a (abc_witt_wx r s 3)) f)
                ==> abc_witt_low r w b
                      (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
                         (abc_count_vec2
                            (abc_witt_waeval (r,poly_ring r (:V))
                               (poly_const r) x o a)
                            (x 3)) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i j. (x:num->num->(V->num)->A) i j IN ring_carrier(poly_ring r (:V))) /\
    (!i. abc_witt_waeval (r,poly_ring r (:V)) (poly_const r) x o
         abc_witt_wx r s i = x i)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_MAP_WAEVAL_WX;
                  RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_POLY_CONST;
    ABC_VANISHING_STABILITY_COMPOSE; ABC_WITT_WX_IN_CARRIER;
    ABC_VANISHING_STABILITY_LOW_WAEVAL; ABC_VANISHING_STABILITY_WAEVAL_POLY]);;

let ABC_VANISHING_STABILITY_ON_PRODUCT = prove
 (`!p s e (r:A ring) (w:V->real) b f G Z Y.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        ~(p divides e) /\ (!i. &0 <= w i) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f) /\
        G IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Z IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_low r w (&1) (G 0)
        ==> abc_witt_low r w b
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
                 (abc_count_vec2
                    (ring_mul (abc_witt_w p s (poly_ring r (:V)))
                       (ring_pow (abc_witt_w p s (poly_ring r (:V))) G e) Z)
                    Y) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_POLY_RING_CARRIER]) THEN
  ABBREV_TAC `x = \i:num. if i = 0 then G else if i = 1 then Z
                          else (Y:num->(V->num)->A)` THEN
  MP_TAC(SPEC_ALL ABC_VANISHING_STABILITY_SPECIALIZE) THEN
  ASM_SMT_TAC[ABC_VANISHING_STABILITY_W_MAP_OPS;
    ABC_VANISHING_STABILITY_FORMAL_FACTOR; RING_MUL; RING_POW;
    ABC_WITT_WX_IN_CARRIER; abc_count_x_base; ABC_WITT_LOW_ANY]);;

let ABC_VANISHING_STABILITY_FORMAL_TRANSLATION = prove
 (`!p s e k (r:A ring) b f.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        ~(p divides e) /\ s + e <= k + 1 /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f)
        ==> abc_witt_low r
              (\v:num#num. abc_count_x_base v +
                           &(if FST v = 2 then k * p EXP (SND v) else 0)) b
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
                 (abc_count_vec2
                    (ring_add (abc_witt_w p s (poly_ring r (:num#num)))
                       (ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
                          (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                             (abc_witt_wx r s 0) e)
                          (abc_witt_wx r s 1))
                       (abc_witt_wx r s 2))
                    (abc_witt_wx r s 3)) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_POLY_RING_CARRIER]) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_WX_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_VANISHING_STABILITY_SHEAR_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->(num#num->num)->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ABC_VANISHING_STABILITY_LOW_OF_SHEAR THEN
  MAP_EVERY EXISTS_TAC
   [`(0,0)`; `\v:num#num. if FST v = 2 then k * p EXP (SND v) else 0`;
    `abc_count_x_base`] THEN
  REWRITE_TAC[ABC_VANISHING_STABILITY_WAEVAL_POLY] THEN CONJ_TAC THENL
   [REWRITE_TAC[abc_count_x_base; REAL_MUL_RID]; ALL_TAC] THEN
  ABBREV_TAC `rd = \v:num#num. if FST v = 2 then k * p EXP (SND v) else 0` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (SPECL [`p:num`; `s:num`] ABC_VANISHING_STABILITY_SEND_VEC2) o
    rand o snd) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW;
    MATCH_MP ABC_VANISHING_STABILITY_W_MAP_OPS
     (SPEC_ALL ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM)] THEN
  ASM_SMT_TAC[ABC_VANISHING_STABILITY_MAP_WX_SAME; RING_ADD_LDISTRIB;
    ABC_VANISHING_STABILITY_ON_PRODUCT; RING_ADD; abc_count_x_base;
    ABC_WITT_BASE_WX; ABC_WITT_LOW_X; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Power divisibility under translation.                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_STABILITY_TRANSLATION = prove
 (`!p s e k (r:A ring) (w:V->real) b f G Z Dl Y.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        (!i. &0 <= w i) /\ s + e <= k + 1 /\ ~(p divides e) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f) /\
        G IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Z IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Dl IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_low r w (&1) (G 0) /\
        abc_witt_w_low p s r w (&k) Dl
        ==> abc_witt_low r w b
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
                 (abc_count_vec2
                    (ring_add (abc_witt_w p s (poly_ring r (:V)))
                       (ring_mul (abc_witt_w p s (poly_ring r (:V)))
                          (ring_pow (abc_witt_w p s (poly_ring r (:V))) G e) Z)
                       Dl)
                    Y) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_POLY_RING_CARRIER]) THEN
  ABBREV_TAC `x = \i:num. if i = 0 then G else if i = 1 then Z
                          else if i = 2 then Dl
                          else (Y:num->(V->num)->A)` THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_WX_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_VANISHING_STABILITY_SPECIALIZE) THEN
  ANTS_TAC THENL [EXPAND_TAC "x" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP ABC_VANISHING_STABILITY_W_MAP_OPS)
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
     [`\v:num#num. abc_count_x_base v +
                   &(if FST v = 2 then k * p EXP (SND v) else 0)`;
      `w:V->real`; `b:real`;
      `ring_add (abc_witt_w p s (poly_ring r (:num#num)))
        (ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
           (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
              (abc_witt_wx (r:A ring) s 0) e) (abc_witt_wx r s 1))
        (abc_witt_wx r s 2)`;
      `f:(num#num->num)->A`]))) THEN
  ASM_SIMP_TAC[ABC_VANISHING_STABILITY_FORMAL_TRANSLATION; RING_ADD; RING_MUL;
               RING_POW] THEN
  EXPAND_TAC "x" THEN REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_count_x_base; PAIR_EQ] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[ARITH] THENL
   [ASM_CASES_TAC `j = 0` THEN ASM_SIMP_TAC[REAL_ADD_RID; ABC_WITT_LOW_ANY];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[ARITH; REAL_ADD_RID] THENL
   [ASM_SIMP_TAC[ABC_WITT_LOW_ANY]; ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[REAL_ADD_RID] THENL
   [ALL_TAC; ASM_SIMP_TAC[ABC_WITT_LOW_ANY]] THEN
  ASM_SMT_TAC[abc_witt_w_low; REAL_OF_NUM_MUL; REAL_OF_NUM_POW;
    ABC_WITT_W_SLOT_GE; POLY_RING_CLAUSES; ABC_WITT_LOW_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The stability lemma (convenient parameters for section 4).                *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_STABILITY = prove
 (`!p s (r:A ring) (w:V->real) e b f G Z Dl Y.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        (!i. &0 <= w i) /\ 0 < e /\ e < p /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f) /\
        G IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Z IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Dl IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        Y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_low r w (&1) (G 0) /\
        abc_witt_w_low p s r w (&e * &s) Dl
        ==> abc_witt_low r w b
              (abc_witt_waeval (r,poly_ring r (:V)) (poly_const r)
                 (abc_count_vec2
                    (ring_add (abc_witt_w p s (poly_ring r (:V)))
                       (ring_mul (abc_witt_w p s (poly_ring r (:V)))
                          (ring_pow (abc_witt_w p s (poly_ring r (:V))) G e) Z)
                       Dl)
                    Y) f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_VANISHING_STABILITY_TRANSLATION THEN
  EXISTS_TAC `e * s:num` THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(s = 0)` THEN UNDISCH_TAC `0 < e` THEN
    SPEC_TAC(`s:num`,`s:num`) THEN SPEC_TAC(`e:num`,`e:num`) THEN
    INDUCT_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[DIVIDES_LE]]);;
