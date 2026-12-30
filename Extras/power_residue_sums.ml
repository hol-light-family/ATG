(* ========================================================================= *)
(* Power residues modulo a prime p. A number prime to p is a primitive root  *)
(* modulo p exactly if it is an l-th power residue for no prime l that       *)
(* divides p - 1; and by the generalized Riemann hypothesis the d-th power   *)
(* residues, for d dividing p - 1, take the d-th part of the sum of          *)
(* Lambda(n) (1 - n/x) over the n <= x, with a remainder O(sqrt(x) log(2 p)) *)
(* that does not depend on d.                                                *)
(*                                                                           *)
(*   PRS_PRIMITIVE_ROOT_CRITERION                                            *)
(*     |- !p n. prime p /\ coprime(n,p)                                      *)
(*              ==> (order p n = p - 1 <=>                                   *)
(*                   !l. prime l /\ l divides p - 1                          *)
(*                       ==> ~(?y. (y EXP l == n) (mod p)))                  *)
(*   PRS_SUBGROUP_CHARACTER_SUM                                              *)
(*     |- !q H n. 1 < q /\                                                   *)
(*                (!a. a IN H ==> coprime(a,q)) /\ 1 IN H /\                 *)
(*                (!a b. a IN H /\ b IN H ==> (a * b) IN H) /\               *)
(*                (!a b. a IN H /\ (a == b) (mod q) ==> b IN H)              *)
(*                ==> vsum {c | dirichlet_character q c /\                   *)
(*                              !a. a IN H ==> c a = Cx(&1)}                 *)
(*                         (\c. c n) =                                       *)
(*                    if n IN H                                              *)
(*                    then Cx(&(phi q) / &(CARD {a | a IN H /\ a < q}))      *)
(*                    else Cx(&0)                                            *)
(*   PRS_POWER_RESIDUE_SUM                                                   *)
(*     |- ?C. !p d x.                                                        *)
(*              prime p /\ d divides p - 1 /\ &1 <= x                        *)
(*              ==> abs(sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\        *)
(*                               ?y. (y EXP d == n) (mod p)}                 *)
(*                          (\n. mangoldt n * (&1 - &n / x)) -               *)
(*                      x / (&2 * &d))                                       *)
(*                  <= C * sqrt x * log(&2 * &p)                             *)
(*                                                                           *)
(* In the usual notation. Let p be a prime. A number n prime to p has the    *)
(* order p - 1 modulo p, that is, it is a primitive root modulo p, if and    *)
(* only if there is no prime l dividing p - 1 such that n is congruent to an *)
(* l-th power modulo p. The second statement is the orthogonality of the     *)
(* characters of a quotient group: for a subgroup H of the units modulo q    *)
(* and a number n, the sum of chi(n) over the Dirichlet characters chi       *)
(* modulo q that are 1 on H is the index of H if n is in H, and 0 if not;    *)
(* from it Extras/miller_test.ml derives that a proper subgroup of the units *)
(* is in the kernel of a character that is not principal. The third: with    *)
(* von Mangoldt's function Lambda, for every d that divides p - 1 and every  *)
(* x >= 1,                                                                   *)
(*                                                                           *)
(*   sum of Lambda(n) (1 - n/x) over the n <= x that are prime to p          *)
(*   and d-th power residues modulo p                                        *)
(*               = x / (2 d) + O(sqrt(x) log(2 p)),                          *)
(*                                                                           *)
(* and the constant depends on nothing. The sum over all n <= x prime to p   *)
(* is x/2 + O(sqrt(x) log(2 p)) (the case d = 1), and the d-th power         *)
(* residues, a subgroup of index d of the units modulo p, take the d-th part *)
(* of it; the remainder does not grow with d, although the sum runs over     *)
(* (p - 1)/d classes modulo p. This is what the generalized Riemann          *)
(* hypothesis gives for the d characters modulo p that are 1 on the d-th     *)
(* powers. The hypothesis is a theorem of this repository for every          *)
(* Dirichlet character (ERH_GRH_DIRICHLET_L_CRITICAL_LINE, RH/grh_main.ml),  *)
(* so the statements have no hypothesis. The first and the third statement   *)
(* are the ground of the bounds for the least primitive root modulo p under  *)
(* the generalized Riemann hypothesis (Wang Yuan, 1959; V. Shoup, 1992),     *)
(* which sift such sums over the primes l that divide p - 1;                 *)
(* Extras/least_primitive_root.ml does this with the linear sieve of HOL     *)
(* Light. In the statements:                                                 *)
(*                                                                           *)
(* - order p n (Library/pocklington.ml of HOL Light) is the order of n in    *)
(*   the group of the units modulo p, and 0 if n is not prime to p.          *)
(*   (y EXP l == n) (mod p) is the congruence of y^l and n modulo p for      *)
(*   natural numbers. For p = 2 no prime divides p - 1 = 1, and every odd n  *)
(*   has the order 1.                                                        *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that c, a  *)
(*   function from the natural numbers to the complex numbers, is a          *)
(*   Dirichlet character modulo q: c(n + q) = c(n), c(n) = 0 exactly if n is *)
(*   not prime to q, and c(m n) = c(m) c(n). vsum is the sum of a finite     *)
(*   family of complex numbers, Cx embeds the real numbers in the complex    *)
(*   numbers and & the natural numbers in the real numbers; phi is Euler's   *)
(*   function.                                                               *)
(* - H stands for a subgroup of the units modulo q, as the set of all        *)
(*   natural numbers in its classes, in the words of BACH_UNIT_GENERATORS of *)
(*   Extras/miller_test.ml: its members are prime to q, 1 is in it, and it   *)
(*   is closed under products and under congruence modulo q. The set         *)
(*   {a | a IN H /\ a < q} has one member of each class of H, so that phi q  *)
(*   divided by the number of its elements is the index of H in the group of *)
(*   the units. The characters of the sum are those that are 1 on H. (An n   *)
(*   that is not prime to q is not in H, and every character is 0 there.)    *)
(* - mangoldt n (Examples/mangoldt.ml) is log l if n is a power l^k, k >= 1, *)
(*   of a prime l, and 0 otherwise. In the third statement x is a real       *)
(*   number, the sum is over the natural numbers n from 1 to x that are      *)
(*   prime to p and congruent to a d-th power modulo p, and log is the       *)
(*   natural logarithm. A multiple of p is congruent to the d-th power of 0, *)
(*   and coprime(n,p) leaves these out. C is one constant for all p, d and   *)
(*   x. No value is given for it here.                                       *)
(*                                                                           *)
(* The route.                                                                *)
(* - The criterion. Let l be a prime that divides p - 1. A number n prime to *)
(*   p is an l-th power residue modulo p exactly if                          *)
(*   n^((p - 1)/l) = 1 (mod p) (POWER_RESIDUE_MODULO_PRIME_EQ of             *)
(*   Library/primitive.ml: Euler's criterion for l-th powers, which rests on *)
(*   the existence of a primitive root), that is, exactly if the order of n  *)
(*   divides (p - 1)/l (ORDER_DIVIDES). Now the order of n divides p - 1     *)
(*   (ORDER_DIVIDES_PHI), and a divisor of a number N that divides N/l for   *)
(*   no prime l dividing N is N itself (DIVIDES_EQ_PRIME_COFACTORS of        *)
(*   Library/prime.ml), while N divides no N/l.                              *)
(* - A subgroup H of the units modulo q; let R be the set of its members     *)
(*   below q. H has inverses (PRS_SUBGROUP_INVERSE): with n it contains      *)
(*   m = n^(phi(q) - 1) mod q, and n m = 1 (mod q) by Euler's theorem        *)
(*   (FERMAT_LITTLE of Library/pocklington.ml); and a number n with          *)
(*   n m = 1 (mod q) for some m in H is the inverse of m, hence in H. For a  *)
(*   character c modulo q the sum of c over R is the number |R| of the       *)
(*   elements of R if c is 1 on H, and 0 if not (PRS_SUBGROUP_SUM). For let  *)
(*   c(h) not be 1, h in H. Multiplication by h modulo q maps R into itself  *)
(*   and is injective there, as h is prime to q; so it permutes R, and the   *)
(*   sum of c over R is c(h) times itself, hence 0.                          *)
(* - The characters that are 1 on H (PRS_SUBGROUP_CHARACTER_SUM). Take the   *)
(*   sum over all characters c modulo q of c(n) times the sum of c over R.   *)
(*   By PRS_SUBGROUP_SUM it is |R| times the sum of c(n) over the characters *)
(*   c that are 1 on H. With the two sums exchanged (VSUM_SWAP) it is the    *)
(*   sum over the h in R of the sum of c(n h) over all characters c, and     *)
(*   this inner sum is phi(q) if n h = 1 (mod q) and 0 if not                *)
(*   (DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS of 100/dirichlet.ml). If n is  *)
(*   in H, exactly one h in R has n h = 1 (mod q), and if n is not in H,     *)
(*   none has (PRS_SUBGROUP_INVERSE). So |R| times the sum in question is    *)
(*   phi(q) or 0, and |R| is not 0, as 1 is in R. Nothing of the structure   *)
(*   of the group of the units is used.                                      *)
(* - The d-th power residues modulo p, for d dividing p - 1                  *)
(*   (PRS_POWER_RESIDUE_CHARACTERS). The numbers prime to p that are         *)
(*   congruent to a d-th power modulo p form such a subgroup H, and          *)
(*   (p - 1)/d of them are below p (COUNT_POWER_RESIDUES_MODULO_PRIMITIVE of *)
(*   Library/primitive.ml, with a primitive root modulo p:                   *)
(*   PRIMITIVE_ROOT_MODULO_PRIME). Let X be the set of the characters modulo *)
(*   p that are 1 on H. Then the sum of c(n) over the c in X is d if n is in *)
(*   H and 0 if not (PRS_SUBGROUP_CHARACTER_SUM with phi(p) = p - 1). The    *)
(*   principal character chi_0 p is in X, and X has d elements (the case     *)
(*   n = 1 of the sum, where every term is 1).                               *)
(* - The sums (PRS_POWER_RESIDUE_SUM). Let S be the sum of                   *)
(*   Lambda(n) (1 - n/x) over the n <= x in H. By the last step d S is the   *)
(*   sum over the c in X of the sums W(c) of c(n) Lambda(n) (1 - n/x) over   *)
(*   all n <= x (VSUM_SWAP again). Extras/grh_character_sums.ml has these    *)
(*   sums for a finite set of characters that contains the principal one     *)
(*   (GCS_CESARO_CHARACTERS): the principal character gives x/2, by the      *)
(*   Riemann hypothesis, and each character at most C sqrt(x) log(2 p) to    *)
(*   the remainder; for the characters other than the principal one this is  *)
(*   the generalized Riemann hypothesis for their L-functions. As X has d    *)
(*   elements, |d S - x/2| <= C d sqrt(x) log(2 p), and the statement        *)
(*   follows on dividing by d. The d characters share the remainder: this is *)
(*   why it does not depend on d.                                            *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PRS_SUBGROUP_INVERSE          a subgroup of the units modulo q contains *)
(*                                 the inverses of its members, and of no    *)
(*                                 other number                              *)
(*   PRS_SUBGROUP_SUM              the sum of a character over the members   *)
(*                                 below q of a subgroup is their number if  *)
(*                                 the character is 1 on the subgroup, and 0 *)
(*                                 if not                                    *)
(*   PRS_POWER_RESIDUE_CHARACTERS  for d dividing p - 1 there are d          *)
(*                                 characters modulo p, the principal one    *)
(*                                 among them, whose sum at n is d if n is a *)
(*                                 d-th power residue prime to p, and 0 if   *)
(*                                 not                                       *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GCS_CESARO_CHARACTERS). Of HOL       *)
(* Light, all of them loaded by that file: Library/primitive.ml              *)
(* (PRIMITIVE_ROOT_MODULO_PRIME, POWER_RESIDUE_MODULO_PRIME_EQ,              *)
(* COUNT_POWER_RESIDUES_MODULO_PRIMITIVE), Library/pocklington.ml (order,    *)
(* ORDER_DIVIDES, ORDER_DIVIDES_PHI, phi, PHI_PRIME, PHI_EQ_0,               *)
(* FERMAT_LITTLE, CONG_IMP_EQ, CONG_MULT_LCANCEL, CONG_MULT, CONG_COPRIME),  *)
(* Library/prime.ml (DIVIDES_EQ_PRIME_COFACTORS, DIVIDES_RMUL2_EQ,           *)
(* PRIME_COPRIME_EQ), 100/dirichlet.ml (dirichlet_character, chi_0,          *)
(* DIRICHLET_CHARACTER_CHI_0, DIRICHLET_CHARACTER_EQ_1,                      *)
(* DIRICHLET_CHARACTER_MUL, DIRICHLET_CHARACTER_CONG,                        *)
(* FINITE_DIRICHLET_CHARACTERS, DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS),    *)
(* Examples/mangoldt.ml (mangoldt), Sieve/nt.ml (FINITE_NUM_RANGE_LE),       *)
(* Multivariate/vectors.ml (VSUM_SWAP, VSUM_INJECTION, VSUM_RESTRICT_SET,    *)
(* VSUM_DELTA), Multivariate/complex_algebra.ml (VSUM_COMPLEX_LMUL,          *)
(* VSUM_COMPLEX_RMUL, VSUM_CX, COMPLEX_RING, COMPLEX_FIELD) and              *)
(* Multivariate/transcendentals.ml (log).                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* PRS_PRIMITIVE_ROOT_CRITERION: a number n prime to the prime p has the     *)
(* order p - 1 modulo p exactly if it is congruent to an l-th power modulo p *)
(* for no prime l that divides p - 1. By POWER_RESIDUE_MODULO_PRIME_EQ, with *)
(* gcd(l,p - 1) = l, and ORDER_DIVIDES, n is congruent to an l-th power      *)
(* exactly if order p n divides (p - 1) DIV l.                               *)
(* - If the order is p - 1, this would say that l (p - 1) divides p - 1      *)
(*   (DIVIDES_DIVIDES_DIV), so that l would divide 1 (DIVIDES_RMUL2_EQ).     *)
(* - If the order, which divides phi p = p - 1 (ORDER_DIVIDES_PHI), divides  *)
(*   (p - 1) DIV l for no prime l that divides p - 1, it is p - 1            *)
(*   (DIVIDES_EQ_PRIME_COFACTORS).                                           *)
(* ------------------------------------------------------------------------- *)

let PRS_PRIMITIVE_ROOT_CRITERION = prove
 (`!p n. prime p /\ coprime(n,p)
         ==> (order p n = p - 1 <=>
              !l. prime l /\ l divides p - 1
                  ==> ~(?y. (y EXP l == n) (mod p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides n) /\ coprime(p,n) /\ ~(p - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_GE_2;
                  ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWER_RESIDUE_MODULO_PRIME_EQ; ORDER_DIVIDES;
               NUMBER_RULE `l divides n ==> gcd(l,n) = l`] THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_DIVIDES_DIV] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `l * n divides n ==> l * n divides 1 * n`)) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL2_EQ; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    DISCH_TAC THEN MATCH_MP_TAC DIVIDES_EQ_PRIME_COFACTORS THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ORDER_DIVIDES_PHI; PHI_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup H of the units modulo q: a set of natural numbers prime to q   *)
(* that contains 1 and is closed under products and under congruence modulo  *)
(* q. PRS_SUBGROUP_INVERSE: n is in H exactly if some m in H below q has     *)
(* n m = 1 (mod q).                                                          *)
(* - Let n be in H. All powers of n are in H, and phi q = SUC k, as q is not *)
(*   0. Then m = (n EXP k) MOD q is in H, and n m is congruent to            *)
(*   n EXP (phi q), which is 1 modulo q (FERMAT_LITTLE).                     *)
(* - Let n m = 1 (mod q) with m in H. By the first part some k in H has      *)
(*   m k = 1 (mod q). Then n is congruent to k, hence in H.                  *)
(* ------------------------------------------------------------------------- *)

let PRS_SUBGROUP_INVERSE = prove
 (`!q H n. 1 < q /\
           (!a. a IN H ==> coprime(a,q)) /\ 1 IN H /\
           (!a b. a IN H /\ b IN H ==> (a * b) IN H) /\
           (!a b. a IN H /\ (a == b) (mod q) ==> b IN H)
           ==> (n IN H <=> ?m. m IN H /\ m < q /\ (n * m == 1) (mod q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. n IN H ==> ?m. m IN H /\ m < q /\ (n * m == 1) (mod q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!k. (a EXP k) IN H` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[EXP]; ALL_TAC] THEN
    MP_TAC(SPEC `phi q` num_CASES) THEN
    ASM_SIMP_TAC[PHI_EQ_0; ARITH_RULE `1 < q ==> ~(q = 0)`] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    EXISTS_TAC `(a EXP k) MOD q` THEN
    ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `1 < q ==> ~(q = 0)`] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `a EXP k` THEN
      ASM_REWRITE_TAC[CONG; MOD_MOD_REFL];
      MP_TAC(SPECL [`a:num`; `q:num`] FERMAT_LITTLE) THEN
      ASM_SIMP_TAC[EXP; CONG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC MOD_DOWN_CONV THEN REFL_TAC];
    ALL_TAC] THEN
  EQ_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(n * m == 1) (mod q)` THEN
  UNDISCH_TAC `(m * k == 1) (mod q)` THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* PRS_SUBGROUP_SUM: for a character c modulo q, the sum of c over the set R *)
(* of the members of H below q is the number of the elements of R if c is 1  *)
(* on H, and 0 if not. (That 1 is in H is not needed here.) In the first     *)
(* case every term is 1. In the second some h in H has c(h) not 1. The map   *)
(* r -> (h r) MOD q sends R into R and is injective there                    *)
(* (CONG_MULT_LCANCEL, as h is prime to q), so the sum v of c over R is the  *)
(* sum of c((h r) MOD q) = c(h) c(r) over R (VSUM_INJECTION), that is,       *)
(* v = c(h) v, and v = 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let PRS_SUBGROUP_SUM = prove
 (`!q H c. 1 < q /\
           (!a. a IN H ==> coprime(a,q)) /\
           (!a b. a IN H /\ b IN H ==> (a * b) IN H) /\
           (!a b. a IN H /\ (a == b) (mod q) ==> b IN H) /\
           dirichlet_character q c
           ==> vsum {a | a IN H /\ a < q} c =
               if !a. a IN H ==> c a = Cx(&1)
               then Cx(&(CARD {a | a IN H /\ a < q})) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = {a:num | a IN H /\ a < q}` THEN
  SUBGOAL_THEN
   `~(q = 0) /\ FINITE(R:num->bool) /\ !a:num. a IN R <=> a IN H /\ a < q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:num | a < q}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS `vsum R (\a:num. Cx(&1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MATCH_MP_TAC(COMPLEX_RING
   `!a. v = a * v /\ ~(a = Cx(&1)) ==> v = Cx(&0)`) THEN
  EXISTS_TAC `(c:num->complex) h` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:num->complex`; `\r. (h * r) MOD q`; `R:num->bool`]
    VSUM_INJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`h * r:num`; `(h * r) MOD q`]) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[CONG; MOD_MOD_REFL];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONG_MULT_LCANCEL THEN EXISTS_TAC `h:num` THEN
      ASM_SIMP_TAC[CONG]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  TRANS_TAC EQ_TRANS `(c:num->complex) (h * r)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[CONG; MOD_MOD_REFL];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* PRS_SUBGROUP_CHARACTER_SUM: the sum of c(n) over the characters c modulo  *)
(* q that are 1 on H is phi(q) / |R| if n is in H and 0 if not, R being the  *)
(* set of the members of H below q. |R| is not 0, as 1 is in R; so it is     *)
(* enough that |R| times the sum is phi(q) or 0.                             *)
(* - The sum over all characters c of the sums of c(n h) over the h in R is  *)
(*   the sum over the h in R of the sums of c(n h) over all characters c     *)
(*   (VSUM_SWAP).                                                            *)
(* - On the left c(n h) = c(n) c(h), and the sum of c over R is |R| if c is  *)
(*   1 on H and 0 if not (PRS_SUBGROUP_SUM): the left side is |R| times the  *)
(*   sum of c(n) over the characters that are 1 on H (VSUM_RESTRICT_SET).    *)
(* - On the right the inner sum is phi(q) if n h = 1 (mod q) and 0 if not    *)
(*   (DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS). If n is in H, some m in R    *)
(*   has n m = 1 (mod q) (PRS_SUBGROUP_INVERSE), and an h in R with          *)
(*   n h = 1 (mod q) is m (CONG_MULT_LCANCEL, as n is prime to q;            *)
(*   CONG_IMP_EQ): the right side is phi(q) (VSUM_DELTA). If n is not in H,  *)
(*   no h in R has n h = 1 (mod q), and the right side is 0.                 *)
(* ------------------------------------------------------------------------- *)

let PRS_SUBGROUP_CHARACTER_SUM = prove
 (`!q H n. 1 < q /\ (!a. a IN H ==> coprime(a,q)) /\ 1 IN H /\
           (!a b. a IN H /\ b IN H ==> (a * b) IN H) /\
           (!a b. a IN H /\ (a == b) (mod q) ==> b IN H)
           ==> vsum {c | dirichlet_character q c /\
                         !a. a IN H ==> c a = Cx(&1)} (\c. c n) =
               if n IN H then Cx(&(phi q) / &(CARD {a | a IN H /\ a < q}))
               else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = {a:num | a IN H /\ a < q}` THEN
  SUBGOAL_THEN
   `FINITE(R:num->bool) /\ (!a:num. a IN R <=> a IN H /\ a < q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:num | a < q}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&(CARD(R:num->bool))) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&(CARD(R:num->bool))) *
    vsum {c | dirichlet_character q c /\ !a. a IN H ==> c a = Cx(&1)}
         (\c. c n) =
    if n IN H then Cx(&(phi q)) else Cx(&0)`
  MP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `~(Cx(&(CARD(R:num->bool))) = Cx(&0))` THEN
    COND_CASES_TAC THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD] THEN
  MP_TAC(ISPECL
   [`\(c:num->complex) (h:num). c (n * h)`;
    `{c | dirichlet_character q c}`; `R:num->bool`] VSUM_SWAP) THEN
  ASM_SIMP_TAC[FINITE_DIRICHLET_CHARACTERS; ARITH_RULE `1 < q ==> 1 <= q`;
               DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a1 /\ b1 = b ==> a1 = b1 ==> a = b`) THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE
     `{c | dirichlet_character q c /\ P c} =
      {c | c IN {c | dirichlet_character q c} /\ P c}`] THEN
    REWRITE_TAC[VSUM_RESTRICT_SET] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `H:num->bool`; `c:num->complex`]
      PRS_SUBGROUP_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `H:num->bool`; `n:num`] PRS_SUBGROUP_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(n:num) IN H` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `vsum R (\h:num. if h = m then Cx(&(phi q)) else vec 0)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[VSUM_DELTA]] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:num` THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN STRIP_TAC THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_MULT_LCANCEL THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[CONG_TRANS; CONG_SYM];
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `h:num` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* PRS_POWER_RESIDUE_CHARACTERS: for a prime p and a divisor d of p - 1      *)
(* there is a set X of d characters modulo p, the principal one among them,  *)
(* such that the sum of c(n) over the c in X is d if n is prime to p and     *)
(* congruent to a d-th power modulo p, and 0 for every other n.              *)
(* - The set H of the numbers prime to p that are congruent to a d-th power  *)
(*   modulo p contains 1, is closed under products ((y z)^d = y^d z^d) and   *)
(*   under congruence modulo p, and (p - 1) DIV d of its members are below p *)
(*   (COUNT_POWER_RESIDUES_MODULO_PRIMITIVE for a primitive root modulo p,   *)
(*   PRIMITIVE_ROOT_MODULO_PRIME, with phi p = p - 1 and gcd(d,p - 1) = d).  *)
(* - X is the set of the characters modulo p that are 1 on H. It is finite   *)
(*   (FINITE_DIRICHLET_CHARACTERS) and contains chi_0 p.                     *)
(* - The sum of c(n) over X is (p - 1) / ((p - 1) DIV d) = d if n is in H    *)
(*   and 0 if not (PRS_SUBGROUP_CHARACTER_SUM).                              *)
(* - At n = 1 every term of the sum is 1 (DIRICHLET_CHARACTER_EQ_1), so the  *)
(*   number of the elements of X is d.                                       *)
(* ------------------------------------------------------------------------- *)

let PRS_POWER_RESIDUE_CHARACTERS = prove
 (`!p d. prime p /\ d divides p - 1
         ==> ?X. FINITE X /\ CARD X = d /\ chi_0 p IN X /\
                 (!c. c IN X ==> dirichlet_character p c) /\
                 !n. vsum X (\c. c n) =
                     if coprime(n,p) /\ ?y. (y EXP d == n) (mod p)
                     then Cx(&d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `H = {n | coprime(n,p) /\ ?y. (y EXP d == n) (mod p)}` THEN
  SUBGOAL_THEN `1 < p /\ ~(p = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN H ==> coprime(a,p)) /\ 1 IN H /\
    (!a b. a IN H /\ b IN H ==> (a * b) IN H) /\
    (!a b. a IN H /\ (a == b) (mod p) ==> b IN H)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM; COPRIME_1] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      EXISTS_TAC `1` THEN REWRITE_TAC[EXP_ONE; CONG_REFL];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `z:num`))) THEN
      ASM_REWRITE_TAC[COPRIME_LMUL] THEN EXISTS_TAC `y * z:num` THEN
      REWRITE_TAC[MULT_EXP] THEN MATCH_MP_TAC CONG_MULT THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:num`)) ASSUME_TAC) THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[CONG_COPRIME; COPRIME_SYM];
        EXISTS_TAC `y:num` THEN ASM_MESON_TAC[CONG_TRANS]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD {a | a IN H /\ a < p} = (p - 1) DIV d` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `d:num`]
      COUNT_POWER_RESIDUES_MODULO_PRIMITIVE) THEN
    ASM_SIMP_TAC[PHI_PRIME; NUMBER_RULE `d divides n ==> gcd(d,n) = d`] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIMITIVE_ROOT_MODULO_PRIME]; ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = {c | dirichlet_character p c /\ !a. a IN H ==> c a = Cx(&1)}` THEN
  EXISTS_TAC `X:(num->complex)->bool` THEN
  SUBGOAL_THEN
   `FINITE(X:(num->complex)->bool) /\
    (!c. c IN X ==> dirichlet_character p c) /\ chi_0 p IN X`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    REWRITE_TAC[IN_ELIM_THM; DIRICHLET_CHARACTER_CHI_0; chi_0] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{c | dirichlet_character p c}` THEN
      REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS] THEN SET_TAC[];
      SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vsum X (\c:num->complex. c n) = if n IN H then Cx(&d) else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`p:num`; `H:num->bool`; `n:num`]
      PRS_SUBGROUP_CHARACTER_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[PHI_PRIME] THEN COND_CASES_TAC THEN
    REWRITE_TAC[CX_INJ] THEN
    UNDISCH_TAC `~(p - 1 = 0)` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM; DIV_MULT; GSYM REAL_OF_NUM_MUL] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum X (\c:num->complex. c 1) = Cx(&(CARD(X:(num->complex)->bool)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `vsum X (\c:num->complex. Cx(&1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
        ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]];
    EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* PRS_POWER_RESIDUE_SUM: the sum S of Lambda(n) (1 - n/x) over the n <= x   *)
(* that are prime to p and congruent to a d-th power modulo p is             *)
(* x / (2 d) + O(sqrt(x) log(2 p)), with one constant for all p, d and x:    *)
(* the constant of GCS_CESARO_CHARACTERS. Let X be the set of characters of  *)
(* PRS_POWER_RESIDUE_CHARACTERS, and for a character c let W(c) be the sum   *)
(* of c(n) Lambda(n) (1 - n/x) over all n <= x.                              *)
(* - The sum of W over X differs from x/2 by at most C d sqrt(x) log(2 p)    *)
(*   (GCS_CESARO_CHARACTERS for X, which has d elements and contains         *)
(*   chi_0 p, with the coefficients 1).                                      *)
(* - The sum of W over X is d S: with the two sums exchanged (VSUM_SWAP) the *)
(*   term at n is Lambda(n) (1 - n/x) times the sum of c(n) over X, which is *)
(*   d for the n of S and 0 for the others (VSUM_RESTRICT_SET).              *)
(* - d S - x/2 = d (S - x / (2 d)), and d is not 0.                          *)
(* ------------------------------------------------------------------------- *)

let PRS_POWER_RESIDUE_SUM = prove
 (`?C. !p d x. prime p /\ d divides p - 1 /\ &1 <= x
               ==> abs(sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
                                ?y. (y EXP d == n) (mod p)}
                           (\n. mangoldt n * (&1 - &n / x)) -
                       x / (&2 * &d))
                   <= C * sqrt x * log(&2 * &p)`,
  X_CHOOSE_TAC `C:real` GCS_CESARO_CHARACTERS THEN EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `d:num`; `x:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `d:num`] PRS_POWER_RESIDUE_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= p /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `d divides p - 1` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p:num`; `X:(num->complex)->bool`; `\c:num->complex. Cx(&1)`;
    `x:real`]) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
               COMPLEX_MUL_LID] THEN
  ABBREV_TAC
   `s = sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
                 ?y. (y EXP d == n) (mod p)}
            (\n. mangoldt n * (&1 - &n / x))` THEN
  SUBGOAL_THEN
   `vsum X (\c. vsum {n | 1 <= n /\ &n <= x}
                     (\n. c n * Cx(mangoldt n) * Cx(&1 - &n / x))) =
    Cx(&d * s)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\(c:num->complex) (n:num). c n * Cx(mangoldt n) * Cx(&1 - &n / x)`;
      `X:(num->complex)->bool`; `{n | 1 <= n /\ &n <= x}`] VSUM_SWAP) THEN
    ASM_REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN EXPAND_TAC "s" THEN
    SUBGOAL_THEN
     `{n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
           ?y. (y EXP d == n) (mod p)} =
      {n | n IN {n | 1 <= n /\ &n <= x} /\
           coprime(n,p) /\ ?y. (y EXP d == n) (mod p)}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUM_LMUL; GSYM VSUM_CX; VSUM_RESTRICT_SET] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; CX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&d * s - x / &2 = &d * (s - x / (&2 * &d))` SUBST1_TAC THENL
   [UNDISCH_TAC `~(d = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; LE_1]);;

prioritize_real();;
prioritize_num();;
