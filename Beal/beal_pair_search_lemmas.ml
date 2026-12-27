(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases as a sieve by    *)
(* residue classes. Definitions and lemmas.                                  *)
(*                                                                           *)
(* The statements proved are the four searches of the Pair cases, stated in  *)
(* Beal/beal_pair_rectangles.ml or by the theorems of the files              *)
(* Beal/beal_pair_search_*.ml, by a method made for HOL Light. This          *)
(* file has only what Beal/pbeal_search_lemmas.ml lacks; the OCaml functions *)
(* are in Beal/beal_pair_search_tools.ml.                                    *)
(*                                                                           *)
(* A row of a search is one value v = z^k; the candidates are the y with     *)
(* 0 < y < n; the tested term is the i-th power x^i. The two relations:      *)
(*   beal_ps_ydif i j v y: if y is coprime to v then for all x > 0 neither   *)
(*                         x^i + y^j = v nor x^i + v = y^j;                  *)
(*   beal_ps_ysum i j v y: if y is coprime to v then for all x > 0 not       *)
(*                         y^j + v = x^i.                                    *)
(* BEAL_PS_RECT obtains a rectangle beal_pair_rect i j k Y Z from the        *)
(* statements pbeal_sv_upto (beal_ps_row n k (beal_ps_ydif i j)) nz and (for *)
(* odd j) the same with beal_ps_ysum, n and nz being bounds of the bases.    *)
(*                                                                           *)
(* The proof of a row is a tree of classes of candidates, in a free          *)
(* predicate variable Q on the candidates:                                   *)
(* - beal_ps_cls Q y0 K S: Q holds for y0 + K * s, s < S. A class is split   *)
(*   into the classes y0 + K * b of step K * q, b < q (BEAL_PS_SPLIT), or    *)
(*   into its members (BEAL_PS_FINAL). The lemmas used for a row are stated  *)
(*   for a variable y0 (the base of the class at hand) under hypotheses      *)
(*   beal_ps_rr (y0 MOD a, g) on its residues, so that they are shared by    *)
(*   all classes with these residues, in all rows.                           *)
(* - beal_ps_ykill a w Q: Q holds for all y with y MOD a = w. A class or a   *)
(*   member is dead by such a fact (BEAL_PS_DEADCLS, BEAL_PS_LEAF).          *)
(* - The facts of a row come from one hypothesis beal_ps_hyp (D,Q,v), which  *)
(*   says: for all a, m and all y, if D a m (v MOD m) (y MOD a) then Q y.    *)
(*   For D = beal_ps_ddif i j and Q = beal_ps_ydif i j v it is a theorem     *)
(*   (BEAL_PS_HYP_DIF; BEAL_PS_HYP_SUM for the sum): beal_ps_ddif i j a m r  *)
(*   w says that the residue w modulo a of a candidate is impossible for a   *)
(*   row with residue r modulo m, because y^j has a fixed residue s modulo m *)
(*   on the class and neither r - s nor s - r is the residue of an i-th      *)
(*   power, or because a number d > 1 divides a, w, m and r (then y and v    *)
(*   are not coprime). Such facts on numerals are proved by BEAL_PS_DDIF_RES *)
(*   and BEAL_PS_DDIF_GCD from lists of residues of i-th powers.             *)
(* - Modulo 0 the residue of a number is the number itself (n MOD 0 = n):    *)
(*   the case a = m = 0 serves for single candidates that no residue         *)
(*   excludes, those with a common factor with the base of the row           *)
(*   (BEAL_PS_DDIF_COMMON, for instance y = z when j = k) and the pair       *)
(*   y = 1, v = 1 of a difference (BEAL_PS_DDIF_ONE_ROW).                    *)
(* - beal_ps_rw, beal_ps_cw, beal_ps_hw, beal_ps_kw are the residue          *)
(*   hypotheses, the classes, the hypothesis of a row and the kills of a     *)
(*   modulus in the forms that the proofs of the rows use (see the comment   *)
(*   before their definitions).                                              *)
(* - beal_ps_rng: the rows of an interval, for searches cut into files;      *)
(*   BEAL_PS_CASES: the case analysis over the reduced exponents 4 to 103.   *)
(* - Arithmetic on numerals by certificates: BEAL_PS_MOD_CERT, _MODMUL,      *)
(*   _MOD_SUC, _KPROD_SUC, _LE_CERT.                                         *)
(*                                                                           *)
(* Constants are beal_ps_..., theorems BEAL_PS_.... Priority: num.           *)
(* ========================================================================= *)
(* Pruned for this repository: 74 of the 75 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_pair_rectangles.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_ps_ydif = new_definition
 `beal_ps_ydif (i:num) (j:num) (v:num) (y:num) <=>
    coprime(y,v)
    ==> !x. 0 < x ==> ~(x EXP i + y EXP j = v) /\ ~(x EXP i + v = y EXP j)`;;

let beal_ps_ysum = new_definition
 `beal_ps_ysum (i:num) (j:num) (v:num) (y:num) <=>
    coprime(y,v) ==> !x. 0 < x ==> ~(y EXP j + v = x EXP i)`;;

let beal_ps_all = new_definition
 `beal_ps_all (n:num) (Q:num->bool) <=> !y. 0 < y /\ y < n ==> Q y`;;

let beal_ps_row = new_definition
 `beal_ps_row (n:num) (k:num) (R:num->num->bool) (z:num) <=>
    0 < z ==> beal_ps_all n (R (z EXP k))`;;

let beal_ps_cls = new_definition
 `beal_ps_cls (Q:num->bool) (y0:num) (K:num) (S:num) <=>
    !s. s < S ==> Q (y0 + K * s)`;;

let beal_ps_child = new_definition
 `beal_ps_child (Q:num->bool) (y0:num) (K:num) (q:num) (K':num) (S:num)
                (b:num) <=>
    ?S'. S <= b + q * S' /\ beal_ps_cls Q (y0 + K * b) K' S'`;;

let beal_ps_mem = new_definition
 `beal_ps_mem (Q:num->bool) (y0:num) (K:num) (s:num) <=> Q (y0 + K * s)`;;

let beal_ps_ykill = new_definition
 `beal_ps_ykill (a:num) (w:num) (Q:num->bool) <=> !y. y MOD a = w ==> Q y`;;

let beal_ps_ks = new_definition
 `beal_ps_ks (D:num->bool) (a:num) (Q:num->bool) <=>
    !y. D (y MOD a) ==> Q y`;;

let beal_ps_rr = new_definition
 `beal_ps_rr (p:num#num) <=> FST p = SND p`;;

let beal_ps_hyp = new_definition
 `beal_ps_hyp (p:(num->num->num->num->bool)#(num->bool)#num) <=>
    !a m. beal_ps_ks (FST p a m (SND(SND p) MOD m)) a (FST(SND p))`;;

let beal_ps_nonres = new_definition
 `beal_ps_nonres (m:num) (i:num) (t:num) <=> !x. ~(x EXP i MOD m = t)`;;

let beal_ps_resl = new_definition
 `beal_ps_resl (m:num) (i:num) (L:num list) <=> !x. MEM (x EXP i MOD m) L`;;

let beal_ps_ddif = new_definition
 `beal_ps_ddif (i:num) (j:num) (a:num) (m:num) (r:num) (w:num) <=>
    (?s. (!y. y MOD a = w ==> y EXP j MOD m = s) /\
         (!x. 0 < x ==> ~((x EXP i + s) MOD m = r)) /\
         (!x. 0 < x ==> ~((x EXP i + r) MOD m = s))) \/
    (?d. 1 < d /\ d divides a /\ d divides w /\ d divides m /\ d divides r)`;;

let beal_ps_dsum = new_definition
 `beal_ps_dsum (i:num) (j:num) (a:num) (m:num) (r:num) (w:num) <=>
    (?s. (!y. y MOD a = w ==> y EXP j MOD m = s) /\
         (!x. ~(x EXP i MOD m = (s + r) MOD m))) \/
    (?d. 1 < d /\ d divides a /\ d divides w /\ d divides m /\ d divides r)`;;

(* ------------------------------------------------------------------------- *)
(* From the statements of the search to a rectangle.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_BOUND = prove
 (`!n e B. B <= n EXP e ==> !z. z EXP e < B ==> z < n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `z:num`; `e:num`] EXP_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let BEAL_PS_STMT_DIF = prove
 (`!n nz i j k.
        pbeal_sv_upto (beal_ps_row n k (beal_ps_ydif i j)) nz <=>
        !z y x. 0 < z /\ z < nz /\ 0 < y /\ y < n /\ coprime(y,z EXP k) /\
                0 < x
                ==> ~(x EXP i + y EXP j = z EXP k) /\
                    ~(x EXP i + z EXP k = y EXP j)`,
  REWRITE_TAC[pbeal_sv_upto; beal_ps_row; beal_ps_all; beal_ps_ydif] THEN
  MESON_TAC[]);;

let BEAL_PS_STMT_SUM = prove
 (`!n nz i j k.
        pbeal_sv_upto (beal_ps_row n k (beal_ps_ysum i j)) nz <=>
        !z y x. 0 < z /\ z < nz /\ 0 < y /\ y < n /\ coprime(y,z EXP k) /\
                0 < x
                ==> ~(y EXP j + z EXP k = x EXP i)`,
  REWRITE_TAC[pbeal_sv_upto; beal_ps_row; beal_ps_all; beal_ps_ysum] THEN
  MESON_TAC[]);;

let BEAL_PS_RECT = prove
 (`!i j k Y Z n nz.
        Y <= n EXP j ==> Z <= nz EXP k
        ==> pbeal_sv_upto (beal_ps_row n k (beal_ps_ydif i j)) nz
        ==> (ODD j ==> pbeal_sv_upto (beal_ps_row n k (beal_ps_ysum i j)) nz)
        ==> beal_pair_rect i j k Y Z`,
  ASM_SMT_TAC[BEAL_PS_STMT_DIF; BEAL_PS_STMT_SUM; beal_pair_rect; beal_pair_row;
    BEAL_PS_BOUND]);;

let BEAL_PS_ROW_INTRO = prove
 (`!n k (R:num->num->bool) z.
        beal_ps_all n (R (z EXP k)) ==> beal_ps_row n k R z`,
  SIMP_TAC[beal_ps_row]);;

let BEAL_PS_ROW_ZERO = prove
 (`!n k (R:num->num->bool). beal_ps_row n k R 0`,
  REWRITE_TAC[beal_ps_row; LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Classes of candidates.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_ROOT = prove
 (`!n N Q. SUC N = n ==> beal_ps_cls Q 1 1 N ==> beal_ps_all n Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_ps_cls; beal_ps_all] THEN DISCH_TAC THEN
  X_GEN_TAC `y:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y - 1`) THEN
  SUBGOAL_THEN `1 + 1 * (y - 1) = y` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let BEAL_PS_CHILD = prove
 (`!Q y0 K q K' S b S'.
        S <= b + q * S' ==> beal_ps_cls Q (y0 + K * b) K' S'
        ==> beal_ps_child Q y0 K q K' S b`,
  REWRITE_TAC[beal_ps_child] THEN MESON_TAC[]);;

let BEAL_PS_SPLIT = prove
 (`!Q y0 K q K' S.
        ~(q = 0) ==> K * q = K'
        ==> pbeal_sv_upto (beal_ps_child Q y0 K q K' S) q
        ==> beal_ps_cls Q y0 K S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[pbeal_sv_upto; beal_ps_child; beal_ps_cls] THEN DISCH_TAC THEN
  X_GEN_TAC `s:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s MOD q`) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `S':num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s DIV q`) THEN
  MP_TAC(SPECL [`s:num`; `q:num`] (CONJUNCT2 DIVISION_SIMP)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y0 + K * s MOD q) + (K * q) * s DIV q = y0 + K * s`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN MATCH_MP_TAC] THEN
  SUBGOAL_THEN `q * s DIV q < q * S'` MP_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LT_MULT_LCANCEL]]);;

let BEAL_PS_MEM = prove
 (`!Q y0 K s. Q (y0 + K * s) ==> beal_ps_mem Q y0 K s`,
  REWRITE_TAC[beal_ps_mem]);;

let BEAL_PS_FINAL = prove
 (`!Q y0 K S. pbeal_sv_upto (beal_ps_mem Q y0 K) S ==> beal_ps_cls Q y0 K S`,
  REWRITE_TAC[pbeal_sv_upto; beal_ps_mem; beal_ps_cls]);;

(* ------------------------------------------------------------------------- *)
(* Residues of the base of a class, and what a kill does.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_RR = prove
 (`!x g. x = g ==> beal_ps_rr (x,g)`,
  SIMP_TAC[beal_ps_rr]);;

let BEAL_PS_MOD_ADD = prove
 (`!x y m. (x MOD m + y) MOD m = (x + y) MOD m /\
           (x + y MOD m) MOD m = (x + y) MOD m`,
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let BEAL_PS_RSTEP = prove
 (`!a g kb w y0 c.
        (g + kb) MOD a = w ==> c MOD a = kb ==> beal_ps_rr (y0 MOD a,g)
        ==> beal_ps_rr ((y0 + c) MOD a,w)`,
  ASM_SMT_TAC[beal_ps_rr; MOD_ADD_MOD]);;

let BEAL_PS_LEAF = prove
 (`!a g kb w Q y0 c.
        (g + kb) MOD a = w ==> c MOD a = kb ==> beal_ps_ykill a w Q
        ==> beal_ps_rr (y0 MOD a,g) ==> Q (y0 + c)`,
  ASM_SMT_TAC[beal_ps_rr; beal_ps_ykill; MOD_ADD_MOD]);;

let BEAL_PS_DEADCLS = prove
 (`!a g kb w Q y0 c k K' S'.
        (g + kb) MOD a = w ==> c MOD a = kb ==> a * k = K'
        ==> beal_ps_ykill a w Q ==> beal_ps_rr (y0 MOD a,g)
        ==> beal_ps_cls Q (y0 + c) K' S'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ps_rr; beal_ps_ykill; beal_ps_cls] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_SMT_TAC[MULT_ASSOC; MOD_MULT_ADD;
    MOD_ADD_MOD]);;

let BEAL_PS_KS_YKILL = prove
 (`!D a w Q. D w ==> beal_ps_ks D a Q ==> beal_ps_ykill a w Q`,
  REWRITE_TAC[beal_ps_ks; beal_ps_ykill] THEN MESON_TAC[]);;

let BEAL_PS_HYP_KS = prove
 (`!D Q v a m r.
        v MOD m = r ==> beal_ps_hyp (D,Q,v) ==> beal_ps_ks (D a m r) a Q`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_ps_hyp]);;

(* ------------------------------------------------------------------------- *)
(* The hypothesis of a row holds for the two relations.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_GCD_LEMMA = prove
 (`!d a y. d divides a /\ d divides y MOD a ==> d divides y`,
  ASM_SMT_TAC[DIVIDES_ADD; DIVIDES_LMUL]);;

let BEAL_PS_HYP_DIF = prove
 (`!i j v. beal_ps_hyp (beal_ps_ddif i j,beal_ps_ydif i j v,v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ps_hyp; beal_ps_ks] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ps_ddif; beal_ps_ydif] THEN ASM_SMT_TAC[BEAL_PS_MOD_ADD;
    BEAL_PS_GCD_LEMMA; coprime]);;

let BEAL_PS_HYP_SUM = prove
 (`!i j v. beal_ps_hyp (beal_ps_dsum i j,beal_ps_ysum i j v,v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ps_hyp; beal_ps_ks] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ps_dsum; beal_ps_ysum] THEN ASM_SMT_TAC[MOD_ADD_MOD;
    BEAL_PS_GCD_LEMMA; coprime]);;

(* ------------------------------------------------------------------------- *)
(* Dead residues, on numerals.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_RESL = prove
 (`!m e L. ~(m = 0) ==> pbeal_sv_upto (pbeal_sv_resb m e L) m
           ==> beal_ps_resl m e L`,
  ASM_SMT_TAC[pbeal_sv_upto; pbeal_sv_resb; beal_ps_resl; MOD_EXP_MOD]);;

let BEAL_PS_NONRES = prove
 (`!m e L t. beal_ps_resl m e L ==> ~MEM t L ==> beal_ps_nonres m e t`,
  REWRITE_TAC[beal_ps_resl; beal_ps_nonres] THEN MESON_TAC[]);;

let BEAL_PS_CANCEL = prove
 (`!m x t s. t < m /\ (x + s) MOD m = (t + s) MOD m ==> x MOD m = t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x == t) (mod m)` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!s x y m:num. (x + s == y + s) (mod m) ==> (x == y) (mod m)`) THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[CONG];
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

let BEAL_PS_DDIF_RES = prove
 (`!i j a m r w s t1 t2.
        (!x. x EXP j MOD m = (x MOD a) EXP j MOD m) ==> w EXP j MOD m = s
        ==> t1 < m ==> t2 < m
        ==> (t1 + s) MOD m = r ==> (t2 + r) MOD m = s
        ==> beal_ps_nonres m i t1 ==> beal_ps_nonres m i t2
        ==> beal_ps_ddif i j a m r w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ps_nonres] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_ps_ddif] THEN DISJ1_TAC THEN EXISTS_TAC `s:num` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `x:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `!x. ~(x EXP i MOD m = t1)` THEN
    DISCH_THEN(MP_TAC o SPEC `x:num`) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PS_CANCEL THEN EXISTS_TAC `s:num` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `!x. ~(x EXP i MOD m = t2)` THEN
    DISCH_THEN(MP_TAC o SPEC `x:num`) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PS_CANCEL THEN EXISTS_TAC `r:num` THEN
    ASM_REWRITE_TAC[]]);;

let BEAL_PS_DSUM_RES = prove
 (`!i j a m r w s t.
        (!x. x EXP j MOD m = (x MOD a) EXP j MOD m) ==> w EXP j MOD m = s
        ==> (s + r) MOD m = t ==> beal_ps_nonres m i t
        ==> beal_ps_dsum i j a m r w`,
  ASM_SMT_TAC[beal_ps_nonres; beal_ps_dsum]);;

let BEAL_PS_DDIF_GCD = prove
 (`!i j a m r w d a1 w1 m1 r1.
        1 < d ==> d * a1 = a ==> d * w1 = w ==> d * m1 = m ==> d * r1 = r
        ==> beal_ps_ddif i j a m r w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[beal_ps_ddif] THEN DISJ2_TAC THEN EXISTS_TAC `d:num` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;

let BEAL_PS_DSUM_GCD = prove
 (`!i j a m r w d a1 w1 m1 r1.
        1 < d ==> d * a1 = a ==> d * w1 = w ==> d * m1 = m ==> d * r1 = r
        ==> beal_ps_dsum i j a m r w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[beal_ps_dsum] THEN DISJ2_TAC THEN EXISTS_TAC `d:num` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;

(* The pair y = 1, v = 1 of a difference: the case a = m = 0.                *)

let BEAL_PS_DDIF_ONE = prove
 (`!i j. beal_ps_ddif i j 0 0 1 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ps_ddif; MOD_ZERO] THEN DISJ1_TAC THEN
  EXISTS_TAC `1` THEN ASM_SMT_TAC[EXP_ONE; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The power x^p modulo p^2 is a function of x modulo p.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_BINOM = prove
 (`!n t b k. ?c. (b + n * t) EXP (SUC k) =
                 b EXP (SUC k) + n * t * SUC k * b EXP k + (n * n) * c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[EXP] THEN ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_TAC `c:num`) THEN
    EXISTS_TAC `c * b + t * t * SUC k * b EXP k + n * t * c` THEN
    GEN_REWRITE_TAC LAND_CONV [EXP] THEN ASM_REWRITE_TAC[EXP; ADD1] THEN
    CONV_TAC NUM_RING]);;

let BEAL_PS_AMP_SQ = prove
 (`!p x. x EXP p MOD (p * p) = (x MOD p) EXP p MOD (p * p)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `p:num` num_CASES)
  THENL [REWRITE_TAC[MOD_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `SUC k`] (CONJUNCT2 DIVISION_SIMP)) THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [SYM th]) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  X_CHOOSE_THEN `c:num` SUBST1_TAC
   (SPECL [`SUC k`; `x DIV SUC k`; `x MOD SUC k`; `k:num`] BEAL_PS_BINOM) THEN
  SUBGOAL_THEN
   `!u e d. u + SUC k * e * SUC k * d + (SUC k * SUC k) * c =
            (SUC k * SUC k) * (e * d + c) + u`
   (fun th -> REWRITE_TAC[th; MOD_MULT_ADD]) THEN
  REPEAT GEN_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Rows in an interval (for searches cut into several files), and the case   *)
(* analysis over the list of the reduced exponents from 4 to 103.            *)
(* ------------------------------------------------------------------------- *)

let beal_ps_rng = new_definition
 `beal_ps_rng (P:num->bool) (a:num) (b:num) <=> !z. a <= z /\ z < b ==> P z`;;

let BEAL_PS_RNG_0 = prove
 (`!P a. beal_ps_rng P a a`,
  REWRITE_TAC[beal_ps_rng] THEN ARITH_TAC);;

let BEAL_PS_RNG_SUC = prove
 (`!P a k k'. SUC k = k' ==> beal_ps_rng P a k ==> P k
              ==> beal_ps_rng P a k'`,
  ASM_SMT_TAC[beal_ps_rng]);;

let BEAL_PS_RNG_JOIN = prove
 (`!P a b c. beal_ps_rng P a b ==> beal_ps_rng P b c ==> beal_ps_rng P a c`,
  ASM_SMT_TAC[beal_ps_rng]);;

let BEAL_PS_RNG_UPTO = prove
 (`!P n. P 0 ==> beal_ps_rng P 1 n ==> pbeal_sv_upto P n`,
  ASM_SMT_TAC[beal_ps_rng; pbeal_sv_upto]);;

let BEAL_PS_CASES = prove
 (`!P. (!e. MEM e [4;5;7;11;13;17;19;23;29;31;37;41;43;47;53;59;61;67;71;73;
                   79;83;89;97;101;103] ==> P e) <=>
       P 4 /\ P 5 /\ P 7 /\ P 11 /\ P 13 /\ P 17 /\ P 19 /\ P 23 /\ P 29 /\
       P 31 /\ P 37 /\ P 41 /\ P 43 /\ P 47 /\ P 53 /\ P 59 /\ P 61 /\
       P 67 /\ P 71 /\ P 73 /\ P 79 /\ P 83 /\ P 89 /\ P 97 /\ P 101 /\
       P 103`,
  GEN_TAC THEN REWRITE_TAC[ALL_MEM; ALL]);;

let BEAL_PS_VACUOUS = prove
 (`!p q. (p <=> F) ==> p ==> q`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic on numerals by certificates (the conversions for MOD are slow) *)
(* and incrementally.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_MOD_CERT = prove
 (`!n q m p r. q * m = p ==> p + r = n ==> r < m ==> n MOD m = r`,
  ASM_SMT_TAC[MOD_UNIQ]);;

let BEAL_PS_MODMUL = prove
 (`!u v p q m qm t.
        u * v = p ==> q * m = qm ==> qm + t = p ==> t < m
        ==> (u * v) MOD m = t`,
  ASM_SMT_TAC[BEAL_PS_MOD_CERT]);;

let BEAL_PS_MOD_SUC = prove
 (`!n n' m w w'.
        SUC n = n' ==> n MOD m = w ==> (w + 1) MOD m = w' ==> n' MOD m = w'`,
  ASM_SMT_TAC[BEAL_PS_MOD_ADD]);;

let BEAL_PS_EXP1 = prove
 (`!w m. w < m ==> w EXP 1 MOD m = w`,
  SIMP_TAC[EXP_1; MOD_LT]);;

let BEAL_PS_KPROD_0 = prove
 (`!K a. (K * 0) MOD a = 0`,
  REWRITE_TAC[MULT_CLAUSES; MOD_0]);;

let BEAL_PS_KPROD_SUC = prove
 (`!K a s s' x kk x'.
        SUC s = s' ==> (K * s) MOD a = x ==> K MOD a = kk
        ==> (x + kk) MOD a = x' ==> (K * s') MOD a = x'`,
  ASM_SMT_TAC[MOD_ADD_MOD]);;

let BEAL_PS_LE_CERT = prove
 (`!S b q s' p c. q * s' = p ==> b + p = c ==> S <= c ==> S <= b + q * s'`,
  ASM_SMT_TAC[]);;

let BEAL_PS_MOD0_ADD = prove
 (`!g kb w. g + kb = w ==> (g + kb) MOD 0 = w`,
  SIMP_TAC[MOD_ZERO]);;

let BEAL_PS_MOD0_MUL = prove
 (`!K s kb. K * s = kb ==> (K * s) MOD 0 = kb`,
  SIMP_TAC[MOD_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Candidates with a common factor with the base of the row, and the pair    *)
(* 1, 1, as dead residues modulo 0 (the residue is the candidate itself, the *)
(* residue of the row is z EXP k itself).                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PS_COMMON_LEMMA = prove
 (`!d c1 c2 k z y.
        1 < d /\ d * c1 = y /\ d * c2 = z /\ ~(k = 0)
        ==> ?d. 1 < d /\ d divides 0 /\ d divides y /\ d divides 0 /\
                d divides z EXP k`,
  ASM_SMT_TAC[DIVIDES_0; DIVIDES_RMUL; DIVIDES_REFL; DIVIDES_REXP]);;

let BEAL_PS_DDIF_COMMON = prove
 (`!i j k z y d c1 c2.
        1 < d ==> d * c1 = y ==> d * c2 = z ==> ~(k = 0)
        ==> beal_ps_ddif i j 0 0 (z EXP k) y`,
  ASM_SMT_TAC[beal_ps_ddif; BEAL_PS_COMMON_LEMMA]);;

let BEAL_PS_DSUM_COMMON = prove
 (`!i j k z y d c1 c2.
        1 < d ==> d * c1 = y ==> d * c2 = z ==> ~(k = 0)
        ==> beal_ps_dsum i j 0 0 (z EXP k) y`,
  ASM_SMT_TAC[beal_ps_dsum; BEAL_PS_COMMON_LEMMA]);;

let BEAL_PS_DDIF_ONE_ROW = prove
 (`!i j k. beal_ps_ddif i j 0 0 (1 EXP k) 1`,
  REWRITE_TAC[EXP_ONE; BEAL_PS_DDIF_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The same hypotheses and conclusions in the forms that the proofs of the   *)
(* rows use. The proof of a class is moved into the frame of its parent by   *)
(* an instantiation of the variable y0, whose cost is the size of the terms  *)
(* traversed; numerals are therefore kept under an abstraction of y0, where  *)
(* the substitution of the kernel does not descend (the function is applied  *)
(* to 0 in the definitions below). The residue hypotheses carry a tag, a     *)
(* boolean variable whose name orders them without a look at the numerals.   *)
(* ------------------------------------------------------------------------- *)

let beal_ps_rw = new_definition
 `beal_ps_rw (p:bool#num#(num->num#num)) <=>
    FST(SND p) MOD FST(SND(SND p) 0) = SND(SND(SND p) 0)`;;

let beal_ps_cw = new_definition
 `beal_ps_cw (Q:num->bool) (y:num) (f:num->num#num) <=>
    beal_ps_cls Q y (FST(f 0)) (SND(f 0))`;;

let beal_ps_hw = new_definition
 `beal_ps_hw (f:num->(num->num->num->num->bool)#(num->bool)#num) <=>
    beal_ps_hyp (f 0)`;;

let BEAL_PS_RW = prove
 (`!t y a g. beal_ps_rw (t,y,(\u:num. (a,g))) <=> beal_ps_rr (y MOD a,g)`,
  REWRITE_TAC[beal_ps_rw; beal_ps_rr]);;

let BEAL_PS_CW = prove
 (`!Q y K S. beal_ps_cw Q y (\u:num. (K,S)) <=> beal_ps_cls Q y K S`,
  REWRITE_TAC[beal_ps_cw]);;

let BEAL_PS_HW = prove
 (`!p. beal_ps_hw (\u:num. p) <=> beal_ps_hyp p`,
  REWRITE_TAC[beal_ps_hw]);;

let beal_ps_kw = new_definition
 `beal_ps_kw (f:num->(num->bool)#num#(num->bool)) <=>
    beal_ps_ks (FST(f 0)) (FST(SND(f 0))) (SND(SND(f 0)))`;;

let BEAL_PS_KW = prove
 (`!D a Q. beal_ps_kw (\u:num. (D,a,Q)) <=> beal_ps_ks D a Q`,
  REWRITE_TAC[beal_ps_kw]);;
