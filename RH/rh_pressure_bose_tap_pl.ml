(* ========================================================================= *)
(* The tap and read calculus: sums, finite maxima and powers of reads and    *)
(* tapped reads, Frobenius powers of reads in characteristic p, maxima and   *)
(* products (infimal convolutions) of tapped reads.                          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_basic.ml, RH/rh_pressure_pl_fin_sup.ml,     *)
(* RH/rh_pressure_pl_conv.ml).                                               *)
(*  - The finite maxima are rh_pl_finset_sup s f over a finite nonempty set  *)
(*    s, as in RH/rh_pressure_pl_fin_sup.ml (RH_BOSE_TAPPED_SUP_PRIME and    *)
(*    RH_BOSE_READ_SUP_PRIME).                                               *)
(*  - The rescalings of pairs and of PL functions are rh_pair_rescale and    *)
(*    rh_pl_rescale, for a power n with the factor inv (&n); the infimal     *)
(*    convolution of f and g is rh_pl_conv f g, with the hypothesis          *)
(*    rh_pl_finite_conv f g; convexity of f is rh_pl_cvx f; the pair with    *)
(*    the site s and the intercept b is rh_pair_mk s b.                      *)
(*  - Characteristic p is prime p and ring_char r = p.                       *)
(*  - Signals live in rh_bose_signals r TT; the validity rh_bose r TT is     *)
(*    assumed where the derivations are combined by ring operations.         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_pl_conv.ml";;
needs "RH/rh_pressure_pl_fin_sup.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sums and comparisons.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_READ_SUP_PRIME = prove
 (`!(r:A ring) TT x (s:K->bool) f.
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> rh_bose_read r TT x (f i))
        ==> rh_bose_read r TT x (rh_pl_finset_sup s f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `\g. rh_bose_read (r:A ring) TT x g` RH_PL_FIN_SUP_INDUCTION)) THEN
  ASM_SMT_TAC[RH_BOSE_READ_RULES]);;

let RH_BOSE_READ_ZERO = prove
 (`!(r:A ring) TT f. rh_bose_read r TT (ring_0 (rh_bose_signals r TT)) f`,
  REPEAT GEN_TAC THEN SPEC_TAC(`f:pl`,`f:pl`) THEN
  MATCH_MP_TAC RH_PL_INDUCTION THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL RH_BOSE_READ_RULES)) THEN
    REWRITE_TAC[RH_BOSE_TAPS_ZERO_RULE];
    MESON_TAC[RH_BOSE_READ_RULES];
    ASM_SMT_TAC[RH_BOSE_READ_RULES; rh_pl_le; RH_PL_INF_APPLY]]);;

let RH_BOSE_READ_ADD_SAME = prove
 (`!(r:A ring) TT x y f.
        rh_bose_read r TT x f /\ rh_bose_read r TT y f
        ==> rh_bose_read r TT (ring_add (rh_bose_signals r TT) x y) f`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RH_BOSE_READ_RULES; rh_pl_le; RH_PL_INF_APPLY]);;

let RH_BOSE_READ_SUM = prove
 (`!(r:A ring) TT (s:K->bool) z f.
        rh_bose r TT /\ FINITE s /\ (!i. i IN s ==> rh_bose_read r TT (z i) f)
        ==> rh_bose_read r TT (ring_sum (rh_bose_signals r TT) s z) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; RH_BOSE_READ_ZERO; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RH_BOSE_READ_ADD_SAME]);;

let RH_BOSE_TAPPED_SMUL = prove
 (`!(r:A ring) TT x f c.
        rh_bose r TT /\ rh_bose_tapped r TT x f /\ c IN ring_carrier r
        ==> rh_bose_tapped r TT
              (ring_mul (rh_bose_signals r TT)
                        (rh_signal_c r (rh_bose_l TT) (\l. c)) x) f`,
  REWRITE_TAC[rh_bose_tapped] THEN MESON_TAC[RH_BOSE_TAPS_SMUL]);;

let RH_BOSE_TAPPED_SUM = prove
 (`!(r:A ring) TT (s:K->bool) z f.
        rh_bose r TT /\ FINITE s /\ rh_pl_cvx f /\
        (!i. i IN s ==> rh_bose_tapped r TT (z i) f)
        ==> rh_bose_tapped r TT (ring_sum (rh_bose_signals r TT) s z) f`,
  ASM_SMT_TAC[rh_bose_tapped; RH_BOSE_TAPS_SUM]);;

let RH_BOSE_TAPPED_MONO = prove
 (`!(r:A ring) TT x f g.
        rh_bose_tapped r TT x f /\ rh_pl_cvx g /\ rh_pl_le g f
        ==> rh_bose_tapped r TT x g`,
  REWRITE_TAC[rh_bose_tapped; rh_pl_le] THEN MESON_TAC[REAL_LE_TRANS]);;

let RH_BOSE_TAPPED_READ = prove
 (`!(r:A ring) TT x f. rh_bose_tapped r TT x f ==> rh_bose_read r TT x f`,
  ASM_SMT_TAC[rh_bose_tapped; rh_pl_cvx; RH_BOSE_READ_SUP_PRIME; RH_BOSE_READ_RULES;
    RH_PL_LE_FIN_SUP]);;

(* ------------------------------------------------------------------------- *)
(* Powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_TAPS_ONE = prove
 (`!(r:A ring) TT s.
        rh_bose_taps r TT (ring_1 (rh_bose_signals r TT)) (rh_pair_mk s (&0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_1 (rh_bose_signals (r:A ring) TT) =
    rh_signal_c r (rh_bose_l TT) (\l. ring_1 r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_bose_signals; RH_SIGNAL_RING; rh_signal_c; poly_1];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN REWRITE_TAC[RING_1; rh_view_has]);;

let RH_BOSE_TAPS_POW = prove
 (`!(r:A ring) TT x a n.
        rh_bose r TT /\ rh_bose_taps r TT x a
        ==> rh_bose_taps r TT (ring_pow (rh_bose_signals r TT) x n)
                         (rh_pair_mk (rh_pair_site a) (&n * rh_pair_b a))`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; REAL_MUL_LZERO; RH_BOSE_TAPS_ONE];
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN
     `&(SUC n) * rh_pair_b (a:real^(2,1)finite_sum) =
      rh_pair_b a + &n * rh_pair_b a`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN ASM_REWRITE_TAC[RH_PAIR_MK_PROJ]]);;

let RH_BOSE_TAPS_POW_RESCALE = prove
 (`!(r:A ring) TT x a n.
        rh_bose r TT /\ rh_bose_taps r TT x a
        ==> rh_bose_taps r TT (ring_pow (rh_bose_signals r TT) x n)
                         (rh_pair_rescale a (inv (&n)))`,
  ASM_SMT_TAC[rh_pair_rescale; RH_BOSE_TAPS_POW]);;

let RH_BOSE_TAPPED_POW = prove
 (`!(r:A ring) TT x f n.
        rh_bose r TT /\ rh_bose_tapped r TT x f /\ 0 < n
        ==> rh_bose_tapped r TT (ring_pow (rh_bose_signals r TT) x n)
                           (rh_pl_rescale f (inv (&n)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_tapped] THEN ASM_SMT_TAC[RH_PL_CVX_RESCALE;
    REAL_LE_INV_EQ; RH_PL_RESCALE_MONO; RH_PL_RESCALE_RESCALE;
    REAL_MUL_LINV; RH_PL_RESCALE_ONE; RH_PAIR_PL_RESCALE; RH_BOSE_TAPS_POW_RESCALE;
    RH_PAIR_RESCALE_RESCALE; RH_PAIR_RESCALE_ONE]);;

let RH_BOSE_FROB_ADD_LEMMA = prove
 (`!(s:B ring) x y j.
        prime (ring_char s) /\ x IN ring_carrier s /\ y IN ring_carrier s
        ==> ring_pow s (ring_add s x y) (ring_char s EXP j) =
            ring_add s (ring_pow s x (ring_char s EXP j))
                       (ring_pow s y (ring_char s EXP j))`,
  MATCH_ACCEPT_TAC FROBENIUS_ADD_POWER);;

let RH_BOSE_SIGNAL_FROB = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) x y p j.
        prime p /\ ring_char r = p /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> ring_pow (rh_signal_ring r Ls Xs)
              (ring_add (rh_signal_ring r Ls Xs) x y) (p EXP j) =
            ring_add (rh_signal_ring r Ls Xs)
              (ring_pow (rh_signal_ring r Ls Xs) x (p EXP j))
              (ring_pow (rh_signal_ring r Ls Xs) y (p EXP j))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_SIGNAL_RING; IN_ELIM_THM]) THEN
  REWRITE_TAC[rh_signal_ring; RING_POW_PRODUCT_RING; PRODUCT_RING] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; RH_BOSE_FROB_ADD_LEMMA;
    RING_CHAR_POLY_RING]);;

let RH_BOSE_READ_FROB = prove
 (`!(r:A ring) TT x f p j.
        rh_bose r TT /\ rh_bose_read r TT x f /\ prime p /\ ring_char r = p
        ==> rh_bose_read r TT (ring_pow (rh_bose_signals r TT) x (p EXP j))
                         (rh_pl_rescale f (inv (&p pow j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ c /\ d ==> b ==> e`] THEN
  STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&0 < inv (&(p EXP j))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV; REAL_OF_NUM_LT; EXP_EQ_0; PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SPEC_TAC(`f:pl`,`f:pl`) THEN SPEC_TAC(`x:idx->(idx->num)->A`,`x:idx->(idx->num)->A`) THEN
  SUBGOAL_THEN
   `!x f. rh_bose_read (r:A ring) TT x f
          ==> x IN ring_carrier (rh_bose_signals r TT) /\
              rh_bose_read r TT (ring_pow (rh_bose_signals r TT) x (p EXP j))
                (rh_pl_rescale f (inv (&(p EXP j))))`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RH_BOSE_READ_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL; RH_PAIR_PL_RESCALE; RH_BOSE_READ_RULES;
     RH_BOSE_TAPS_POW_RESCALE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `x:idx->(idx->num)->A`; `y:idx->(idx->num)->A`;
                   `p:num`; `j:num`] RH_BOSE_SIGNAL_FROB) THEN
    ASM_REWRITE_TAC[GSYM rh_bose_signals] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
    EXISTS_TAC `rh_pl_inf (rh_pl_rescale f (inv (&(p EXP j))))
                          (rh_pl_rescale g (inv (&(p EXP j))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_READ_RULES];
      REWRITE_TAC[rh_pl_le; RH_PL_RESCALE_APPLY; RH_PL_INF_APPLY] THEN
      ASM_SMT_TAC[REAL_LE_DIV2_EQ]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
    EXISTS_TAC `rh_pl_sup (rh_pl_rescale f (inv (&(p EXP j))))
                          (rh_pl_rescale g (inv (&(p EXP j))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_READ_RULES];
      REWRITE_TAC[rh_pl_le; RH_PL_RESCALE_APPLY; RH_PL_SUP_APPLY] THEN
      ASM_SMT_TAC[real_max]];
    ASM_SMT_TAC[RH_BOSE_READ_RULES; RH_PL_RESCALE_MONO]]);;

(* ------------------------------------------------------------------------- *)
(* Maxima and products of tapped reads.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_TAPS_TAPPED = prove
 (`!(r:A ring) TT x a.
        rh_bose_taps r TT x a ==> rh_bose_tapped r TT x (rh_pair_pl a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_tapped; RH_PAIR_CVX; RH_PAIR_PL_LE_IFF] THEN
  X_GEN_TAC `b:real^(2,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `b = rh_pair_mk (rh_pair_site a) (rh_pair_b b)` SUBST1_TAC THENL
   [ASM_MESON_TAC[RH_PAIR_MK_PROJ]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_LOWER_RULE THEN
  EXISTS_TAC `rh_pair_b (a:real^(2,1)finite_sum)` THEN
  ASM_REWRITE_TAC[RH_PAIR_MK_PROJ]);;

let RH_BOSE_TAPPED_SUP_PRIME_PL = prove
 (`!(r:A ring) TT x s.
        FINITE s /\ ~(s = {}) /\ (!a. a IN s ==> rh_bose_taps r TT x a)
        ==> rh_bose_tapped r TT x (rh_pl_finset_sup s rh_pair_pl)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_bose_tapped; RH_PL_CVX_SUP_PRIME_PL] THEN
  X_GEN_TAC `p:real^(2,1)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{a:real^(2,1)finite_sum | rh_bose_taps (r:A ring) TT x a}`;
                 `s:real^(2,1)finite_sum->bool`; `p:real^(2,1)finite_sum`]
                RH_PAIR_MEM_OF_LE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[convex; IN_ELIM_THM] THEN
  SMT_TAC[RH_BOSE_TAPS_CONVEX_RULE; RH_BOSE_TAPS_LOWER_RULE]);;

let RH_BOSE_TAPPED_SUP = prove
 (`!(r:A ring) TT x f g.
        rh_bose_tapped r TT x f /\ rh_bose_tapped r TT x g
        ==> rh_bose_tapped r TT x (rh_pl_sup f g)`,
  ASM_SMT_TAC[rh_bose_tapped; rh_pl_cvx; FINITE_UNION; RH_PL_CVX_SUP_UNION_LEMMA;
    RH_BOSE_TAPPED_SUP_PRIME_PL; RH_PL_LE_FIN_SUP]);;

let RH_BOSE_TAPPED_SUP_PRIME = prove
 (`!(r:A ring) TT x (s:K->bool) f.
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> rh_bose_tapped r TT x (f i))
        ==> rh_bose_tapped r TT x (rh_pl_finset_sup s f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `\g. rh_bose_tapped (r:A ring) TT x g` RH_PL_FIN_SUP_INDUCTION)) THEN
  ASM_MESON_TAC[RH_BOSE_TAPPED_SUP]);;

let RH_BOSE_TAPPED_MUL = prove
 (`!(r:A ring) TT x y f g.
        rh_bose_tapped r TT x f /\ rh_bose_tapped r TT y g /\
        rh_pl_finite_conv f g
        ==> rh_bose_tapped r TT (ring_mul (rh_bose_signals r TT) x y)
                           (rh_pl_conv f g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_tapped] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PL_CVX_CONV] THEN
  X_GEN_TAC `a:real^(2,1)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:pl`; `g:pl`; `a:real^(2,1)finite_sum`]
                RH_PL_FINITE_CONV_SPLIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:real`; `c:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a = rh_pair_mk (rh_pair_site a) (b + c)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RH_PAIR_MK_PROJ]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN ASM_SIMP_TAC[]);;
