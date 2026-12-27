(* ========================================================================= *)
(* The finite search below 2^57 as a sieve by residues: definitions and      *)
(* lemmas.                                                                   *)
(*                                                                           *)
(* Source: the paper "Beal's conjecture and primes of order three", Lemma    *)
(* 2.1 (the finite computation). The paper enumerates pairs of powers with   *)
(* machine integers; here the same search is a proof by inference,           *)
(* organized as a sieve: ordinary OCaml finds, for every pair of bases, a    *)
(* modulus modulo which the equation is impossible, and HOL checks it.       *)
(* This file has the definitions and the lemmas of the sieve; the OCaml      *)
(* functions are in Beal/pbeal_search_tools.ml, the runs in                  *)
(* Beal/pbeal_search_1.ml to Beal/pbeal_search_4.ml, and the table           *)
(* PBEAL_SV_TABLE in Beal/pbeal_search.ml.                                   *)
(*                                                                           *)
(* A statement of the search has exponents ex, ey for two bases x, y and an  *)
(* exponent ez for the third term, and says, for all 0 < y < ny and all      *)
(* 0 < x < nx (ny, nx the least numbers whose ey-th, ex-th power is at       *)
(* least 2^57) with x^ex and y^ey coprime:                                   *)
(*   sum:        x^ex + y^ey = z^ez has no solution z with z^ez < 2^57;      *)
(*   difference: neither x^ex + z^ez = y^ey nor y^ey + z^ez = x^ex has a     *)
(*               solution z > 0 with z^ez < 2^57.                            *)
(* In HOL this is pbeal_sv_upto (pbeal_sv_row nx ex ey R) ny with R the      *)
(* relation pbeal_sv_sum ez or pbeal_sv_dif ez between the values v = y^ey   *)
(* and u = x^ex.                                                             *)
(*                                                                           *)
(* The lemmas, in the order of the file:                                     *)
(* - pbeal_sv_upto Q k (Q holds below k) is proved by a chain of k steps     *)
(*   (PBEAL_SV_UPTO_0, PBEAL_SV_UPTO_SUC).                                   *)
(* - Residues of numerals along their binary digits (PBEAL_SV_RES_BIT0,      *)
(*   PBEAL_SV_RES_BIT1), residues of powers (PBEAL_SV_POW_RES,               *)
(*   PBEAL_SV_EVALPOW_EVEN, PBEAL_SV_EVALPOW_ODD).                           *)
(* - pbeal_sv_resl m e L: every e-th power below 2^57 has its residue        *)
(*   modulo m in the list L (from the residues modulo m, PBEAL_SV_RESL_A,    *)
(*   or from the bases below the bound, PBEAL_SV_RESL_B); pbeal_sv_nonres    *)
(*   m e t: t is not such a residue (PBEAL_SV_NONRES).                       *)
(* - A kill is a fact pbeal_sv_kill m s (R v): every u with u MOD m = s      *)
(*   has R v u. It holds when v MOD m = r and (s + r) MOD m, resp. both      *)
(*   differences of r and s, is not the residue of an ez-th power            *)
(*   (PBEAL_SV_KILL_SUM, PBEAL_SV_KILL_DIF), or when a number d > 1 divides  *)
(*   m, r and s, since then u and v are not coprime (PBEAL_SV_KILL_SUM_GCD,  *)
(*   PBEAL_SV_KILL_DIF_GCD). The pair 1, 1 of a difference is excluded by    *)
(*   z > 0 (PBEAL_SV_DIF_ONE).                                               *)
(* - The bases x are split into residue classes, pbeal_sv_cls n e M c Q: Q   *)
(*   holds for x^e for all 0 < x < n with x MOD M = c. A class is split      *)
(*   into the classes modulo M * q (PBEAL_SV_SPLIT), is dead by a kill       *)
(*   modulo m when x^e modulo m is constant on it (PBEAL_SV_DEAD, with       *)
(*   PBEAL_SV_AMP_STD, PBEAL_SV_AMP_16, PBEAL_SV_AMP_25), or is reduced to   *)
(*   its members (PBEAL_SV_MEMBERS).                                         *)
(*                                                                           *)
(* Constants are pbeal_sv_..., theorems PBEAL_SV_....                        *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 55 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let pbeal_sv_kill = new_definition
 `pbeal_sv_kill (m:num) (s:num) (Q:num->bool) <=> !u. u MOD m = s ==> Q u`;;

let pbeal_sv_cls = new_definition
 `pbeal_sv_cls (n:num) (e:num) (M:num) (c:num) (Q:num->bool) <=>
    !x. 0 < x /\ x < n /\ x MOD M = c ==> Q (x EXP e)`;;

let pbeal_sv_all = new_definition
 `pbeal_sv_all (n:num) (e:num) (Q:num->bool) <=>
    !x. 0 < x /\ x < n ==> Q (x EXP e)`;;

let pbeal_sv_upto = new_definition
 `pbeal_sv_upto (Q:num->bool) (k:num) <=> !n. n < k ==> Q n`;;

let pbeal_sv_sum = new_definition
 `pbeal_sv_sum (ez:num) (v:num) (u:num) <=>
    coprime(u,v) ==> !z. z EXP ez < 2 EXP 57 ==> ~(u + v = z EXP ez)`;;

let pbeal_sv_dif = new_definition
 `pbeal_sv_dif (ez:num) (v:num) (u:num) <=>
    coprime(u,v)
    ==> !z. 0 < z /\ z EXP ez < 2 EXP 57
            ==> ~(u + z EXP ez = v) /\ ~(v + z EXP ez = u)`;;

let pbeal_sv_row = new_definition
 `pbeal_sv_row (n:num) (ex:num) (ey:num) (R:num->num->bool) (y:num) <=>
    0 < y ==> pbeal_sv_all n ex (R (y EXP ey))`;;

let pbeal_sv_clsj = new_definition
 `pbeal_sv_clsj (n:num) (e:num) (M:num) (q:num) (c:num) (Q:num->bool)
                (j:num) <=>
    pbeal_sv_cls n e (M * q) (c + j * M) Q`;;

let pbeal_sv_memj = new_definition
 `pbeal_sv_memj (n:num) (e:num) (M:num) (c:num) (Q:num->bool) (j:num) <=>
    0 < c + j * M /\ c + j * M < n ==> Q ((c + j * M) EXP e)`;;

let pbeal_sv_resb = new_definition
 `pbeal_sv_resb (m:num) (e:num) (L:num list) (w:num) <=>
    MEM (w EXP e MOD m) L`;;

let pbeal_sv_resl = new_definition
 `pbeal_sv_resl (m:num) (e:num) (L:num list) <=>
    !z. z EXP e < 2 EXP 57 ==> MEM (z EXP e MOD m) L`;;

let pbeal_sv_nonres = new_definition
 `pbeal_sv_nonres (m:num) (e:num) (t:num) <=>
    !z. z EXP e < 2 EXP 57 ==> ~(z EXP e MOD m = t)`;;

(* ------------------------------------------------------------------------- *)
(* Chains over an initial segment.                                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_UPTO_0 = prove
 (`!Q. pbeal_sv_upto Q 0`,
  REWRITE_TAC[pbeal_sv_upto; LT]);;

let PBEAL_SV_UPTO_SUC = prove
 (`!Q k k'. SUC k = k' ==> pbeal_sv_upto Q k ==> Q k ==> pbeal_sv_upto Q k'`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[pbeal_sv_upto; LT] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Residues of numerals, bit by bit.                                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_RES_ZERO = prove
 (`!m. _0 MOD m = 0`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` MOD_0) THEN REWRITE_TAC[NUMERAL]);;

let PBEAL_SV_RES_BIT0 = prove
 (`!m w w0 n. (w + w) MOD m = w0 ==> n MOD m = w ==> BIT0 n MOD m = w0`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `BIT0 n = n + n` SUBST1_TAC THENL
   [REWRITE_TAC[BIT0]; REWRITE_TAC[MOD_ADD_MOD]]);;

let PBEAL_SV_RES_BIT1 = prove
 (`!m w w0 w1 n.
        (w + w) MOD m = w0 ==> (w0 + 1) MOD m = w1 ==> n MOD m = w
        ==> BIT1 n MOD m = w1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `BIT1 n = (n + n) + 1` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [BIT1] THEN REWRITE_TAC[ADD1]; ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_MOD] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL]);;

let PBEAL_SV_RES_NUMERAL = prove
 (`!n m w. n MOD m = w ==> NUMERAL n MOD m = w`,
  REWRITE_TAC[NUMERAL]);;

let PBEAL_SV_MODADD_LT = prove
 (`!a b c m. a + b = c ==> c < m ==> (a + b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[MOD_LT]);;

let PBEAL_SV_MODADD_GE = prove
 (`!a b c m s. a + b = s ==> m + c = s ==> c < m ==> (a + b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Residues of powers.                                                       *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_POW_RES = prove
 (`!m e w t x. w EXP e MOD m = t ==> x MOD m = w ==> x EXP e MOD m = t`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_EXP_MOD]);;

let PBEAL_SV_POWW = prove
 (`!m e w t n. w EXP e MOD m = t ==> n MOD m = w
               ==> NUMERAL n EXP e MOD m = t`,
  REWRITE_TAC[NUMERAL; PBEAL_SV_POW_RES]);;

let PBEAL_SV_LEAFW = prove
 (`!m e w s n Q. w EXP e MOD m = s ==> n MOD m = w
                 ==> pbeal_sv_kill m s Q ==> Q (NUMERAL n EXP e)`,
  REWRITE_TAC[NUMERAL; pbeal_sv_kill] THEN MESON_TAC[PBEAL_SV_POW_RES]);;

let PBEAL_SV_EVALPOW_EVEN = prove
 (`!w f e m u t. f + f = e ==> w EXP f MOD m = u ==> (u * u) MOD m = t
                 ==> w EXP e MOD m = t`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXP_ADD; MOD_MULT_MOD2]);;

let PBEAL_SV_EVALPOW_ODD = prove
 (`!w f e m u v t.
        SUC(f + f) = e ==> w EXP f MOD m = u ==> (u * u) MOD m = v
        ==> (v * w) MOD m = t ==> w EXP e MOD m = t`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXP; EXP_ADD] THEN
  CONV_TAC(RAND_CONV(LAND_CONV(LAND_CONV(REWR_CONV MOD_MULT_MOD2)))) THEN
  REWRITE_TAC[MOD_MULT_LMOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_AC]);;

let PBEAL_SV_BOUND = prove
 (`!n e. 2 EXP 57 <= n EXP e ==> !z. z EXP e < 2 EXP 57 ==> z < n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `z:num`; `e:num`] EXP_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lists of residues of powers.                                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_RESB = prove
 (`!m e L w t. w EXP e MOD m = t ==> MEM t L ==> pbeal_sv_resb m e L w`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[pbeal_sv_resb]);;

let PBEAL_SV_RESL_A = prove
 (`!m e L. ~(m = 0) ==> pbeal_sv_upto (pbeal_sv_resb m e L) m
           ==> pbeal_sv_resl m e L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_resb; pbeal_sv_resl] THEN
  DISCH_TAC THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z MOD m`) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; MOD_EXP_MOD]);;

let PBEAL_SV_RESL_B = prove
 (`!m e L nz. (!z. z EXP e < 2 EXP 57 ==> z < nz)
              ==> pbeal_sv_upto (pbeal_sv_resb m e L) nz
              ==> pbeal_sv_resl m e L`,
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_resb; pbeal_sv_resl] THEN
  MESON_TAC[]);;

let PBEAL_SV_MEM_HEAD = prove
 (`!(h:num) t. MEM h (CONS h t)`,
  REWRITE_TAC[MEM]);;

let PBEAL_SV_MEM_TAIL = prove
 (`!(a:num) h t. MEM a t ==> MEM a (CONS h t)`,
  SIMP_TAC[MEM]);;

let PBEAL_SV_NOTMEM_NIL = prove
 (`!(a:num). ~MEM a []`,
  REWRITE_TAC[MEM]);;

let PBEAL_SV_NOTMEM_CONS = prove
 (`!(a:num) h t. ~(a = h) ==> ~MEM a t ==> ~MEM a (CONS h t)`,
  SIMP_TAC[MEM]);;

let PBEAL_SV_NONRES = prove
 (`!m e L t. pbeal_sv_resl m e L ==> ~MEM t L ==> pbeal_sv_nonres m e t`,
  REWRITE_TAC[pbeal_sv_resl; pbeal_sv_nonres] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kills: by a residue that is not a power, or by a common factor.           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_KILL_SUM = prove
 (`!m ez r s t v.
        (s + r) MOD m = t ==> pbeal_sv_nonres m ez t ==> v MOD m = r
        ==> pbeal_sv_kill m s (pbeal_sv_sum ez v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pbeal_sv_nonres; pbeal_sv_kill; pbeal_sv_sum] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC `u:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `(s + r) MOD m = t` THEN
  ASM_MESON_TAC[MOD_ADD_MOD]);;

let PBEAL_SV_KILL_DIF = prove
 (`!m ez r s t1 t2 v.
        t1 < m ==> t2 < m ==> (s + t1) MOD m = r ==> (r + t2) MOD m = s
        ==> pbeal_sv_nonres m ez t1 ==> pbeal_sv_nonres m ez t2
        ==> v MOD m = r
        ==> pbeal_sv_kill m s (pbeal_sv_dif ez v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pbeal_sv_nonres; pbeal_sv_kill; pbeal_sv_dif] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b t. t < m /\ (a + t) MOD m = b /\ (a + z EXP ez) MOD m = b
            ==> z EXP ez MOD m = t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z EXP ez == t) (mod m)` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a x y m:num. (a + x == a + y) (mod m) ==> (x == y) (mod m)`) THEN
      EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[CONG];
      REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a w. (a MOD m + w) MOD m = (a + w) MOD m` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`s:num`; `r:num`; `t1:num`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3));
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:num`; `s:num`; `t2:num`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3))] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [UNDISCH_TAC `u MOD m = s` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    UNDISCH_TAC `v MOD m = r` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let PBEAL_SV_GCD_LEMMA = prove
 (`!d m1 s1 m s u. d * m1 = m /\ d * s1 = s /\ u MOD m = s ==> d divides u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SPEC_TAC(`u DIV m`,`a:num`) THEN GEN_TAC THEN
  UNDISCH_THEN `d * m1 = m` (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `d * s1 = s` (SUBST1_TAC o SYM) THEN
  CONV_TAC NUMBER_RULE);;

let PBEAL_SV_KILL_SUM_GCD = prove
 (`!d m1 r1 s1 m r s ez v.
        1 < d ==> d * m1 = m ==> d * r1 = r ==> d * s1 = s ==> v MOD m = r
        ==> pbeal_sv_kill m s (pbeal_sv_sum ez v)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_kill; pbeal_sv_sum] THEN X_GEN_TAC `u:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d divides u /\ d divides v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_SV_GCD_LEMMA]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d = 1` MP_TAC THENL
   [ASM_SMT_TAC[coprime]; ASM_ARITH_TAC]);;

let PBEAL_SV_KILL_DIF_GCD = prove
 (`!d m1 r1 s1 m r s ez v.
        1 < d ==> d * m1 = m ==> d * r1 = r ==> d * s1 = s ==> v MOD m = r
        ==> pbeal_sv_kill m s (pbeal_sv_dif ez v)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_kill; pbeal_sv_dif] THEN X_GEN_TAC `u:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d divides u /\ d divides v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_SV_GCD_LEMMA]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d = 1` MP_TAC THENL
   [ASM_SMT_TAC[coprime]; ASM_ARITH_TAC]);;

(* The one pair that no residue excludes: 1 and 1 in a difference.           *)

let PBEAL_SV_DIF_ONE = prove
 (`!ez ex ey. pbeal_sv_dif ez (1 EXP ey) (1 EXP ex)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_sv_dif; EXP_ONE] THEN DISCH_TAC THEN
  X_GEN_TAC `z:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 + n = 1 <=> n = 0`; EXP_EQ_0] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tree of residue classes of the bases.                                 *)
(* ------------------------------------------------------------------------- *)

(* x^e modulo m is a function of x modulo q: for q = m, and for the pairs    *)
(* (2,16) with e = 4 and (5,25) with e = 5.                                  *)

let PBEAL_SV_AMP_STD = prove
 (`!m e x. x EXP e MOD m = (x MOD m) EXP e MOD m`,
  REWRITE_TAC[MOD_EXP_MOD]);;

let PBEAL_SV_AMP_16 = prove
 (`!x. x EXP 4 MOD 16 = (x MOD 2) EXP 4 MOD 16`,
  GEN_TAC THEN
  SUBGOAL_THEN `x EXP 4 MOD 16 = (x MOD 16) EXP 4 MOD 16 /\
                x MOD 2 = (x MOD 16) MOD 2`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[MOD_EXP_MOD] THEN
    MP_TAC(SPECL [`x:num`; `2`; `8`] MOD_MOD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `16`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`x MOD 16`,`w:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let PBEAL_SV_AMP_25 = prove
 (`!x. x EXP 5 MOD 25 = (x MOD 5) EXP 5 MOD 25`,
  GEN_TAC THEN
  SUBGOAL_THEN `x EXP 5 MOD 25 = (x MOD 25) EXP 5 MOD 25 /\
                x MOD 5 = (x MOD 25) MOD 5`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[MOD_EXP_MOD] THEN
    MP_TAC(SPECL [`x:num`; `5`; `5`] MOD_MOD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `25`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`x MOD 25`,`w:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let PBEAL_SV_DEAD = prove
 (`!n e M c q m k w s Q.
        (!x. x EXP e MOD m = (x MOD q) EXP e MOD m)
        ==> q * k = M ==> c MOD q = w ==> w EXP e MOD m = s
        ==> pbeal_sv_kill m s Q ==> pbeal_sv_cls n e M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_TAC THEN REWRITE_TAC[pbeal_sv_kill; pbeal_sv_cls] THEN
  DISCH_TAC THEN X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  SUBGOAL_THEN `x MOD q = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`x:num`; `q:num`; `k:num`] MOD_MOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let PBEAL_SV_SPLIT = prove
 (`!n e M q c Q.
        ~(q = 0) ==> pbeal_sv_upto (pbeal_sv_clsj n e M q c Q) q
        ==> pbeal_sv_cls n e M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_clsj; pbeal_sv_cls] THEN DISCH_TAC THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x DIV M) MOD q`) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MOD_MULT_MOD] THEN ARITH_TAC);;

let PBEAL_SV_CLSJ = prove
 (`!n e M q c Q j M' t c'.
        M * q = M' ==> j * M = t ==> c + t = c' ==> pbeal_sv_cls n e M' c' Q
        ==> pbeal_sv_clsj n e M q c Q j`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[pbeal_sv_clsj]);;

let PBEAL_SV_MEMBERS = prove
 (`!n e M c Q k.
        ~(M = 0) ==> n <= k * M ==> pbeal_sv_upto (pbeal_sv_memj n e M c Q) k
        ==> pbeal_sv_cls n e M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_memj; pbeal_sv_cls] THEN DISCH_TAC THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x DIV M`) THEN
  MP_TAC(SPECL [`x:num`; `M:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c + x DIV M * M = x` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `k * M <= x DIV M * M` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC]);;

let PBEAL_SV_MEMJ_IN = prove
 (`!n e M c Q j t x.
        j * M = t ==> c + t = x ==> Q (x EXP e)
        ==> pbeal_sv_memj n e M c Q j`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SIMP_TAC[pbeal_sv_memj]);;

let PBEAL_SV_MEMJ_ZERO = prove
 (`!n e M c Q j t.
        j * M = t ==> c + t = 0 ==> pbeal_sv_memj n e M c Q j`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[pbeal_sv_memj; LT_REFL]);;

let PBEAL_SV_MEMJ_OUT = prove
 (`!n e M c Q j t x.
        j * M = t ==> c + t = x ==> n <= x ==> pbeal_sv_memj n e M c Q j`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SIMP_TAC[pbeal_sv_memj; GSYM NOT_LE]);;

let PBEAL_SV_ROOT = prove
 (`!n e Q. pbeal_sv_cls n e 1 0 Q ==> pbeal_sv_all n e Q`,
  REWRITE_TAC[pbeal_sv_cls; pbeal_sv_all; MOD_1]);;

let PBEAL_SV_ROW_INTRO = prove
 (`!n ex ey (R:num->num->bool) y.
        pbeal_sv_all n ex (R (y EXP ey)) ==> pbeal_sv_row n ex ey R y`,
  SIMP_TAC[pbeal_sv_row]);;

let PBEAL_SV_ROW_ZERO = prove
 (`!n ex ey (R:num->num->bool). pbeal_sv_row n ex ey R 0`,
  REWRITE_TAC[pbeal_sv_row; LT_REFL]);;
