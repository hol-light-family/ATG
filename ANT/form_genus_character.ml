(* ========================================================================= *)
(* The generalized genus character on integral binary quadratic forms. A     *)
(* form is a triple (a,b,c) of integers, standing for a x^2 + b x y + c y^2, *)
(* with the discriminant b^2 - 4 a c; (n / d) is the Jacobi symbol. For a    *)
(* natural number d,                                                         *)
(*                                                                           *)
(*   form_genus_character d (a,b,c) = 0 unless d divides the discriminant    *)
(*                           and the form represents an integer prime to d;  *)
(*                           otherwise 1 if it represents an integer n prime *)
(*                           to d with (n / d) = 1, and -1 if it does not.   *)
(*                                                                           *)
(* For odd squarefree d this is the character chi_d of Gross, Kohnen and     *)
(* Zagier: its value is the symbol of every represented integer prime to d.  *)
(*                                                                           *)
(*   FORM_GENUS_CHARACTER_PRODUCT     the explicit formula: if d divides the *)
(*                                    discriminant, the product over the     *)
(*                                    primes p of d of (c / p) if p divides  *)
(*                                    a, and of (a / p) otherwise            *)
(*   FORM_GENUS_CHARACTER_REPRESENTS  the value is (n / d) for every integer *)
(*                                    n prime to d that the form represents  *)
(*   FORM_GENUS_CHARACTER_CASES       the values are 0, 1, -1 (every d)      *)
(*   FORM_GENUS_CHARACTER_CONG        it depends on a, b, c modulo d only    *)
(*                                    (every d)                              *)
(*   FORM_GENUS_CHARACTER_SUBST       invariance under a linear substitution *)
(*                                    of the variables whose determinant is  *)
(*                                    prime to d (every d: FGCH_SUBST_GEN)   *)
(*   FORM_GENUS_CHARACTER_FLIP        the form (a,-b,c)                      *)
(*   FORM_GENUS_CHARACTER_SCALE       the form (t a,t b,t c) has the value   *)
(*                                    (t / d) times that of (a,b,c)          *)
(*   FORM_GENUS_CHARACTER_DEGENERATE  the form (0,b,c): (c / d) if d divides *)
(*                                    b, and 0 otherwise                     *)
(*   FORM_GENUS_CHARACTER_MUL         the character of d1 d2 is the product  *)
(*                                    of the characters of d1 and d2         *)
(*                                                                           *)
(* Auxiliary results of general use: the Jacobi symbol modulo a squarefree   *)
(* number is the product of the symbols modulo its primes                    *)
(* (FGCH_JACOBI_SQUAREFREE); a form represents an integer prime to d <> 0    *)
(* iff no prime of d divides a, b and c (FGCH_COPRIME_VALUE); the character  *)
(* is 0 iff d does not divide the discriminant or no represented integer is  *)
(* prime to d (FGCH_EQ_0, every d); the character of an odd prime            *)
(* (FGCH_PRIME) and of d = 1 (FGCH_ONE).                                     *)
(*                                                                           *)
(* Proofs. At an odd prime p that divides the discriminant D, the identity   *)
(* 4 a (a x^2 + b x y + c y^2) = (2 a x + b y)^2 - D y^2 shows that every    *)
(* represented integer prime to p has the symbol (a / p) if p does not       *)
(* divide a; if p divides a it divides b, the form is c y^2 modulo p, and    *)
(* the symbol is (c / p) (FGCH_LOCAL). The symbol modulo a squarefree d is   *)
(* the product over the primes of d, which gives the value of the symbol at  *)
(* every represented integer prime to d (FGCH_VALUE). Modulo a prime that    *)
(* does not divide a, b and c one of the values a, c, a + b + c at (1,0),    *)
(* (0,1), (1,1) is not 0 (FGCH_NONDIVISIBLE_VALUE), and the Chinese          *)
(* remainder theorem, by induction on coprime factors, gives an integer      *)
(* prime to d. A substitution g maps the values of the new form into those   *)
(* of the old one, and the adjugate of g maps the values n of the old form   *)
(* to values det(g)^2 n of the new one.                                      *)
(*                                                                           *)
(* Sources: B. Gross, W. Kohnen and D. Zagier, "Heegner points and           *)
(* derivatives of L-series. II", section I.2 (the generalized genus          *)
(* character); J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and *)
(* harmonic weak Maass forms", section 4.                                    *)
(*                                                                           *)
(* Uses: Library/prime.ml (INDUCT_COPRIME_STRONG), Library/pocklington.ml    *)
(* (squarefree) and Library/jacobi.ml (int_jacobi; it loads                  *)
(* Library/integer.ml: int_prime, integer coprimality).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 26 theorems of this file are kept.  *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/jacobi.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definition.                                                           *)
(* ------------------------------------------------------------------------- *)

let form_genus_character = new_definition
 `form_genus_character (d:num) (a:int,b:int,c:int) =
        if (&d:int) divides (b pow 2 - &4 * a * c) /\
           (?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d))
        then if ?x y:int.
                   coprime(a * x pow 2 + b * x * y + c * y pow 2,&d) /\
                   int_jacobi(a * x pow 2 + b * x * y + c * y pow 2,&d) = &1
             then &1 else -- &1
        else (&0:int)`;;

(* ------------------------------------------------------------------------- *)
(* Immediate consequences of the definition, for every d: the values, the    *)
(* vanishing, the dependence on the coefficients modulo d, the modulus 1.    *)
(* ------------------------------------------------------------------------- *)

let FORM_GENUS_CHARACTER_CASES = prove
 (`!d a b c. form_genus_character d (a,b,c) = &0 \/
             form_genus_character d (a,b,c) = &1 \/
             form_genus_character d (a,b,c) = -- &1`,
  ASM_SMT_TAC[form_genus_character]);;

let FGCH_EQ_0 = prove
 (`!d a b c.
        form_genus_character d (a,b,c) = &0 <=>
        ~((&d:int) divides (b pow 2 - &4 * a * c) /\
          ?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d))`,
  ASM_SMT_TAC[form_genus_character]);;

let FGCH_ONE = prove
 (`!a b c. form_genus_character 1 (a,b,c) = &1`,
  REWRITE_TAC[form_genus_character; INT_DIVIDES_1; INT_COPRIME_1;
              INT_JACOBI_1]);;

let FORM_GENUS_CHARACTER_CONG = prove
 (`!d a b c a' b' c'.
        (a == a') (mod &d) /\ (b == b') (mod &d) /\ (c == c') (mod &d)
        ==> form_genus_character d (a,b,c) =
            form_genus_character d (a',b',c')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[form_genus_character] THEN
  SUBGOAL_THEN
   `(&d:int) divides (b pow 2 - &4 * a * c) <=>
    (&d:int) divides (b' pow 2 - &4 * a' * c')`
  SUBST1_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int. (a * x pow 2 + b * x * y + c * y pow 2 ==
               a' * x pow 2 + b' * x * y + c' * y pow 2) (mod &d)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d) <=>
              coprime(a' * x pow 2 + b' * x * y + c' * y pow 2,&d)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_MESON_TAC[INTEGER_RULE
     `!u v n:int. (u == v) (mod n) ==> (coprime(u,n) <=> coprime(v,n))`];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_JACOBI_CONG]);;

(* ------------------------------------------------------------------------- *)
(* The symbol of a represented integer at an odd prime that divides the      *)
(* discriminant.                                                             *)
(* ------------------------------------------------------------------------- *)

let FGCH_SIGNS = prove
 (`!u v:int.
        (u = -- &1 \/ u = &0 \/ u = &1) /\ (v = -- &1 \/ v = &0 \/ v = &1) /\
        u * v = &1
        ==> v = u`,
  ASM_SMT_TAC[]);;

let FGCH_COPRIME_SQUARE = INTEGER_RULE
 `!u v p:int. (u == v pow 2) (mod p) /\ coprime(u,p) ==> coprime(v,p)`;;

let FGCH_PRIME_NUM = prove
 (`!p. prime p /\ ~(p = 2)
       ==> int_prime(&p) /\ ~(&p:int = &0) /\ coprime(&2:int,&p)`,
  ASM_SMT_TAC[INT_PRIME; num_coprime; COPRIME_2; PRIME_ODD]);;

let FGCH_LOCAL = prove
 (`!p a b c x y:int.
        prime p /\ ~(p = 2) /\
        (&p:int) divides (b pow 2 - &4 * a * c) /\
        coprime(a * x pow 2 + b * x * y + c * y pow 2,&p)
        ==> int_jacobi(a * x pow 2 + b * x * y + c * y pow 2,&p) =
            if (&p:int) divides a then int_jacobi(c,&p)
            else int_jacobi(a,&p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` FGCH_PRIME_NUM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `(&p:int) divides b` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&p:int) divides b pow 2 - &4 * a * c` THEN
      UNDISCH_TAC `(&p:int) divides a` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `int_jacobi(c * y pow 2,&p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_JACOBI_CONG THEN
      UNDISCH_TAC `(&p:int) divides b` THEN
      UNDISCH_TAC `(&p:int) divides a` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[INT_JACOBI_LMUL; INT_JACOBI_SQUARED] THEN
    SUBGOAL_THEN `coprime(y:int,&p)`
     (fun th -> ASM_REWRITE_TAC[th; INT_MUL_RID]) THEN
    UNDISCH_TAC
     `coprime(a * x pow 2 + b * x * y + c * y pow 2,(&p:int))` THEN
    UNDISCH_TAC `(&p:int) divides b` THEN
    UNDISCH_TAC `(&p:int) divides a` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a:int,&p)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC FGCH_SIGNS THEN REWRITE_TAC[INT_JACOBI_CASES] THEN
  SUBGOAL_THEN
   `(&2 pow 2 * a * (a * x pow 2 + b * x * y + c * y pow 2):int ==
     (&2 * a * x + b * y) pow 2) (mod &p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(&p:int) divides b pow 2 - &4 * a * c` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&2 * a * x + b * y:int,&p)` ASSUME_TAC THENL
   [MATCH_MP_TAC FGCH_COPRIME_SQUARE THEN
    EXISTS_TAC
     `&2 pow 2 * a * (a * x pow 2 + b * x * y + c * y pow 2):int` THEN
    ASM_REWRITE_TAC[INT_COPRIME_LMUL; INT_COPRIME_LPOW];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_JACOBI_CONG) THEN
  ASM_REWRITE_TAC[INT_JACOBI_LMUL; INT_JACOBI_SQUARED; INT_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobi symbol modulo a squarefree number as a product over its        *)
(* primes, and the symbol of a represented integer prime to d.               *)
(* ------------------------------------------------------------------------- *)

let FGCH_JACOBI_SQUAREFREE = prove
 (`!d n. squarefree d
         ==> int_jacobi(n,&d) =
             iproduct {p | prime p /\ p divides d} (\p. int_jacobi(n,&p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPECL [`n:int`; `&d:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  TRANS_TAC EQ_TRANS `int_jacobi(&m,&d)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_JACOBI_CONG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_JACOBI_NUMS] THEN
  GEN_REWRITE_TAC LAND_CONV [JACOBI] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `index p d = 1` SUBST1_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_INDEX; INDEX_EQ_0; PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[INT_POW_1] THEN
  TRANS_TAC EQ_TRANS `int_jacobi(&m,&p)` THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_JACOBI_NUMS] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    MATCH_MP_TAC INT_JACOBI_CONG THEN
    UNDISCH_TAC `(&m:int == n) (mod &d)` THEN
    UNDISCH_TAC `(p:num) divides d` THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE]);;

let FGCH_VALUE = prove
 (`!d a b c x y:int.
        ODD d /\ squarefree d /\
        (&d:int) divides (b pow 2 - &4 * a * c) /\
        coprime(a * x pow 2 + b * x * y + c * y pow 2,&d)
        ==> int_jacobi(a * x pow 2 + b * x * y + c * y pow 2,&d) =
            iproduct {p | prime p /\ p divides d}
                     (\p. if (&p:int) divides a then int_jacobi(c,&p)
                          else int_jacobi(a,&p))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FGCH_JACOBI_SQUAREFREE] THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC FGCH_LOCAL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[DIVIDES_2];
    UNDISCH_TAC `(&d:int) divides b pow 2 - &4 * a * c` THEN
    UNDISCH_TAC `(p:num) divides d` THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC
     `coprime(a * x pow 2 + b * x * y + c * y pow 2,(&d:int))` THEN
    UNDISCH_TAC `(p:num) divides d` THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* A form represents an integer prime to d <> 0 iff no prime of d divides    *)
(* its three coefficients.                                                   *)
(* ------------------------------------------------------------------------- *)

let FGCH_NONDIVISIBLE_VALUE = prove
 (`!p a b c:int.
        ~(p divides a /\ p divides b /\ p divides c)
        ==> ?x y. ~(p divides a * x pow 2 + b * x * y + c * y pow 2)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(p:int) divides a` THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`] THEN
    ASM_REWRITE_TAC[INT_ARITH
     `(a:int) * &1 pow 2 + b * &1 * &0 + c * &0 pow 2 = a`]] THEN
  ASM_CASES_TAC `(p:int) divides c` THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`] THEN
    ASM_REWRITE_TAC[INT_ARITH
     `(a:int) * &0 pow 2 + b * &0 * &1 + c * &1 pow 2 = c`]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `&1:int`] THEN
  REWRITE_TAC[INT_ARITH
   `(a:int) * &1 pow 2 + b * &1 * &1 + c * &1 pow 2 = a + b + c`] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let FGCH_COPRIME_CONG = INTEGER_RULE
 `!a b c x y x' y' n:int.
        (x == x') (mod n) /\ (y == y') (mod n) /\
        coprime(a * x' pow 2 + b * x' * y' + c * y' pow 2,n)
        ==> coprime(a * x pow 2 + b * x * y + c * y pow 2,n)`;;

let FGCH_COPRIME_VALUE = prove
 (`!a b c:int. !d.
        ~(d = 0)
        ==> ((?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d)) <=>
             !p. prime p /\ p divides d
                 ==> ~((&p:int) divides a /\ (&p:int) divides b /\
                       (&p:int) divides c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[num_divides] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!p d u:int. p divides d /\ p divides u /\ coprime(u,d)
                    ==> p divides &1`) THEN
      MAP_EVERY EXISTS_TAC
       [`&d:int`; `(a:int) * x pow 2 + b * x * y + c * y pow 2`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!p a b c x y:int.
            p divides a /\ p divides b /\ p divides c
            ==> p divides (a * x pow 2 + b * x * y + c * y pow 2)`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 1` THENL
   [ASM_REWRITE_TAC[INT_COPRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `1 < d` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN SPEC_TAC(`d:num`,`d:num`) THEN
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:int` (X_CHOOSE_TAC `y2:int`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:int` (X_CHOOSE_TAC `y1:int`)) THEN
    SUBGOAL_THEN `coprime(&m:int,&n)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
    MP_TAC(SPECL [`&m:int`; `&n:int`; `x1:int`; `x2:int`] (INTEGER_RULE
     `!m n u v:int. coprime(m,n)
                    ==> ?x. (x == u) (mod m) /\ (x == v) (mod n)`)) THEN
    MP_TAC(SPECL [`&m:int`; `&n:int`; `y1:int`; `y2:int`] (INTEGER_RULE
     `!m n u v:int. coprime(m,n)
                    ==> ?x. (x == u) (mod m) /\ (x == v) (mod n)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
    ASM_SMT_TAC[INT_OF_NUM_MUL; INT_COPRIME_RMUL; FGCH_COPRIME_CONG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    ASM_SIMP_TAC[DIVIDES_REXP; DIVIDES_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FGCH_NONDIVISIBLE_VALUE) THEN
    ASM_SMT_TAC[INT_OF_NUM_POW; INT_COPRIME_RPOW; INT_COPRIME_SYM;
      INT_PRIME_COPRIME_EQ; INT_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The character of an odd squarefree d: the symbol of the represented       *)
(* integers, the explicit formula.                                           *)
(* ------------------------------------------------------------------------- *)

let FORM_GENUS_CHARACTER_REPRESENTS = prove
 (`!d a b c x y.
        ODD d /\ squarefree d /\
        (&d:int) divides (b pow 2 - &4 * a * c) /\
        coprime(a * x pow 2 + b * x * y + c * y pow 2,&d)
        ==> form_genus_character d (a,b,c) =
            int_jacobi(a * x pow 2 + b * x * y + c * y pow 2,&d)`,
  ASM_SMT_TAC[form_genus_character; FGCH_VALUE; INT_JACOBI_EQ_0;
    INT_JACOBI_CASES]);;

let FORM_GENUS_CHARACTER_PRODUCT = prove
 (`!d a b c.
        ODD d /\ squarefree d
        ==> form_genus_character d (a,b,c) =
            if (&d:int) divides (b pow 2 - &4 * a * c)
            then iproduct {p | prime p /\ p divides d}
                          (\p. if (&p:int) divides a then int_jacobi(c,&p)
                               else int_jacobi(a,&p))
            else &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[FGCH_EQ_0]] THEN
  ASM_CASES_TAC
   `?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d)`
  THENL
   [ASM_SMT_TAC[FORM_GENUS_CHARACTER_REPRESENTS; FGCH_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `form_genus_character d (a,b,c) = &0` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FGCH_EQ_0]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[IPRODUCT_EQ_0; FINITE_SPECIAL_DIVISORS; EXISTS_IN_GSPEC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[FGCH_COPRIME_VALUE; NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_JACOBI_EQ_0; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!p c:int. p divides c /\ coprime(c,p) ==> p divides &1`) THEN
    EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1]]);;

let FGCH_PRIME = prove
 (`!p a b c.
        prime p /\ ~(p = 2)
        ==> form_genus_character p (a,b,c) =
            if (&p:int) divides (b pow 2 - &4 * a * c)
            then if (&p:int) divides a then int_jacobi(c,&p)
                 else int_jacobi(a,&p)
            else &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`]
    FORM_GENUS_CHARACTER_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; PRIME_IMP_SQUAREFREE];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `{q | prime q /\ q divides p} = {p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; DIVIDES_REFL];
    REWRITE_TAC[IPRODUCT_SING]]);;

(* ------------------------------------------------------------------------- *)
(* Substitutions: the form q(p x + q y, r x + s y) for a matrix whose        *)
(* determinant p s - q r is prime to d; in particular (a,-b,c).              *)
(* ------------------------------------------------------------------------- *)

let FGCH_SUBST_GEN = prove
 (`!d a b c p q r s.
        coprime(p * s - q * r,&d)
        ==> form_genus_character d
              (a * p pow 2 + b * p * r + c * r pow 2,
               &2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s,
               a * q pow 2 + b * q * s + c * s pow 2) =
            form_genus_character d (a,b,c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[form_genus_character;
    INT_ARITH `(&2 * (a:int) * p * q + b * (p * s + q * r) + &2 * c * r * s)
    pow 2 - &4 * (a * p pow 2 + b * p * r + c * r pow 2) * (a * q pow 2 + b * q
    * s + c * s pow 2) = (p * s - q * r) pow 2 * (b pow 2 - &4 * a * c)`;
    INT_ARITH `((a:int) * p pow 2 + b * p * r + c * r pow 2) * x pow 2 + (&2 *
    a * p * q + b * (p * s + q * r) + &2 * c * r * s) * x * y + (a * q pow 2 +
    b * q * s + c * s pow 2) * y pow 2 = a * (p * x + q * y) pow 2 + b * (p * x
    + q * y) * (r * x + s * y) + c * (r * x + s * y) pow 2`] THEN
  SUBGOAL_THEN
   `(&d:int) divides (p * s - q * r) pow 2 * (b pow 2 - &4 * a * c) <=>
    (&d:int) divides (b pow 2 - &4 * a * c)`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int.
        a * (p * (s * x - q * y) + q * (p * y - r * x)) pow 2 +
        b * (p * (s * x - q * y) + q * (p * y - r * x)) *
            (r * (s * x - q * y) + s * (p * y - r * x)) +
        c * (r * (s * x - q * y) + s * (p * y - r * x)) pow 2 =
        (p * s - q * r) pow 2 * (a * x pow 2 + b * x * y + c * y pow 2)`
  ASSUME_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((?x y:int. coprime(a * (p * x + q * y) pow 2 +
                        b * (p * x + q * y) * (r * x + s * y) +
                        c * (r * x + s * y) pow 2,&d)) <=>
     (?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d))) /\
    ((?x y:int. coprime(a * (p * x + q * y) pow 2 +
                        b * (p * x + q * y) * (r * x + s * y) +
                        c * (r * x + s * y) pow 2,&d) /\
                int_jacobi(a * (p * x + q * y) pow 2 +
                           b * (p * x + q * y) * (r * x + s * y) +
                           c * (r * x + s * y) pow 2,&d) = &1) <=>
     (?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d) /\
                int_jacobi(a * x pow 2 + b * x * y + c * y pow 2,&d) = &1))`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN (EQ_TAC THENL [MESON_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int`
   (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s * x - q * y:int`; `p * y - r * x:int`] THEN
  ASM_REWRITE_TAC[INT_COPRIME_LMUL; INT_COPRIME_LPOW; INT_JACOBI_LMUL;
                  INT_JACOBI_SQUARED; INT_MUL_RID] THEN
  ASM_SMT_TAC[INT_JACOBI_0]);;

let FORM_GENUS_CHARACTER_SUBST = prove
 (`!d a b c p q r s.
        ODD d /\ squarefree d /\ coprime(p * s - q * r,&d)
        ==> form_genus_character d
              (a * p pow 2 + b * p * r + c * r pow 2,
               &2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s,
               a * q pow 2 + b * q * s + c * s pow 2) =
            form_genus_character d (a,b,c)`,
  SIMP_TAC[FGCH_SUBST_GEN]);;

let FORM_GENUS_CHARACTER_FLIP = prove
 (`!d a b c.
        ODD d /\ squarefree d
        ==> form_genus_character d (a,--b,c) =
            form_genus_character d (a,b,c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `a:int`; `b:int`; `c:int`;
                `&1:int`; `&0:int`; `&0:int`; `-- &1:int`]
    FGCH_SUBST_GEN) THEN
  ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of a form, forms without the term in x^2, and the product of    *)
(* the characters of coprime moduli.                                         *)
(* ------------------------------------------------------------------------- *)

let FORM_GENUS_CHARACTER_SCALE = prove
 (`!d t a b c.
        ODD d /\ squarefree d
        ==> form_genus_character d (t * a,t * b,t * c) =
            int_jacobi(t,&d) * form_genus_character d (a,b,c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_CASES_TAC
   `coprime(t:int,&d) /\ (&d:int) divides (b pow 2 - &4 * a * c) /\
    ?x y:int. coprime(a * x pow 2 + b * x * y + c * y pow 2,&d)`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)))) THEN
    MP_TAC(SPEC_ALL FORM_GENUS_CHARACTER_REPRESENTS) THEN
    MP_TAC(SPECL [`d:num`; `t * a:int`; `t * b:int`; `t * c:int`;
                  `x:int`; `y:int`]
      FORM_GENUS_CHARACTER_REPRESENTS) THEN
    ASM_REWRITE_TAC[INT_ARITH
     `((t:int) * b) pow 2 - &4 * (t * a) * t * c =
      t pow 2 * (b pow 2 - &4 * a * c)`;
     INT_ARITH
     `((t:int) * a) * x pow 2 + (t * b) * x * y + (t * c) * y pow 2 =
      t * (a * x pow 2 + b * x * y + c * y pow 2)`] THEN
    ASM_SMT_TAC[INT_COPRIME_LMUL; INT_JACOBI_LMUL; INT_DIVIDES_LMUL];
    POP_ASSUM MP_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `form_genus_character d (t * a,t * b,t * c) = &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FGCH_EQ_0; INT_ARITH
     `((t:int) * b) pow 2 - &4 * (t * a) * t * c =
      t pow 2 * (b pow 2 - &4 * a * c)`;
     INT_ARITH
     `((t:int) * a) * x pow 2 + (t * b) * x * y + (t * c) * y pow 2 =
      t * (a * x pow 2 + b * x * y + c * y pow 2)`] THEN
    REWRITE_TAC[INT_COPRIME_LMUL] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!d t e:int. d divides t pow 2 * e /\ coprime(t,d)
                    ==> d divides e`) THEN
      EXISTS_TAC `t:int` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ASM_SMT_TAC[INT_JACOBI_EQ_0; FGCH_EQ_0]]);;

let FORM_GENUS_CHARACTER_DEGENERATE = prove
 (`!d b c.
        ODD d /\ squarefree d
        ==> form_genus_character d (&0,b,c) =
            if (&d:int) divides b then int_jacobi(c,&d) else &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  COND_CASES_TAC THENL
   [ASM_CASES_TAC `coprime(c:int,&d)` THENL
     [MP_TAC(SPECL [`d:num`; `&0:int`; `b:int`; `c:int`; `&0:int`; `&1:int`]
        FORM_GENUS_CHARACTER_REPRESENTS) THEN
      ASM_SIMP_TAC[INT_ARITH `&0 * &0 pow 2 + (b:int) * &0 * &1 + c * &1 pow 2
        = c`; INT_ARITH `(b:int) pow 2 - &4 * &0 * c = b pow 2`;
        INTEGER_RULE `!d b:int. d divides b ==> d divides b pow 2`];
      SUBGOAL_THEN `int_jacobi(c,&d) = &0` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INT_JACOBI_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[FGCH_EQ_0] THEN STRIP_TAC THEN
      UNDISCH_TAC `~coprime(c:int,&d)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!d b c u v:int.
            d divides b /\
            coprime(&0 * u pow 2 + b * u * v + c * v pow 2,d)
            ==> coprime(c,d)`) THEN
      MAP_EVERY EXISTS_TAC [`b:int`; `x:int`; `y:int`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[FGCH_EQ_0] THEN MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
    REWRITE_TAC[INT_ARITH `(b:int) pow 2 - &4 * &0 * c = b pow 2`] THEN
    ASM_SMT_TAC[INT_SQUAREFREE_DIVPOW]]);;

let FORM_GENUS_CHARACTER_MUL = prove
 (`!d1 d2 a b c.
        ODD d1 /\ ODD d2 /\ squarefree(d1 * d2)
        ==> form_genus_character (d1 * d2) (a,b,c) =
            form_genus_character d1 (a,b,c) *
            form_genus_character d2 (a,b,c)`,
  REWRITE_TAC[SQUAREFREE_MUL] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FORM_GENUS_CHARACTER_PRODUCT; ODD_MULT; SQUAREFREE_MUL] THEN
  SUBGOAL_THEN
   `(&(d1 * d2):int) divides (b pow 2 - &4 * a * c) <=>
    (&d1:int) divides (b pow 2 - &4 * a * c) /\
    (&d2:int) divides (b pow 2 - &4 * a * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `coprime(d1:num,d2)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(&d1:int) divides (b pow 2 - &4 * a * c)` THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO] THEN
  ASM_CASES_TAC `(&d2:int) divides (b pow 2 - &4 * a * c)` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p divides d1 * d2} =
    {p | prime p /\ p divides d1} UNION {p | prime p /\ p divides d2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_DIVPROD_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC IPRODUCT_UNION THEN
  ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS; SQUAREFREE_IMP_NZ; DISJOINT; EXTENSION;
    IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[coprime; PRIME_1]);;
