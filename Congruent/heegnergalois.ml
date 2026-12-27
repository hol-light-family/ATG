(* ========================================================================= *)
(* The action of the Frobenius automorphisms on the Heegner points of level  *)
(* 64 and 32 for the maximal order of Q(sqrt(-N)), N = 7 (mod 8) squarefree, *)
(* and the theorem heegner_points heegner_y0.                                *)
(*                                                                           *)
(* Let K = Q(sqrt(-N)) (imq_field N), O its ring of integers, Cl its class   *)
(* group, and s = fermat_s, t = fermat_t the theta coordinates of            *)
(* Modular/fermat_theta.ml on the Fermat quartic s^4 + t^4 = 1, the theta    *)
(* model of X_0(64). A point of level 64 of a class a is a point z of the    *)
(* upper half-plane with heegner_tau N 1 6 a z (Congruent/heegnertau.ml).    *)
(* The numbers s z and t z at such a point depend on the class only          *)
(* (HEEGNER_TAU_FERMAT_UNIQUE), they are algebraic numbers, and 2 s z and    *)
(* 2 t z are algebraic integers (HEEGNER_TAU_FERMAT_INTEGRAL_1 of            *)
(* Congruent/hasse_congruence.ml).                                           *)
(*                                                                           *)
(*   heegner_fermat_frobenius N l S                                          *)
(*     l is a finite Galois extension of K inside the algebraic numbers      *)
(*     that contains s z and t z for the points z of level 64 of all         *)
(*     classes; S is a finite set of prime ideals of O that contains the     *)
(*     zero ideal; and for a prime ideal P outside S whose norm is a prime   *)
(*     number, a prime ideal Q of the integers of l above P and an           *)
(*     automorphism f of l over K with f x = x^(norm P) (mod Q) for all      *)
(*     integers x of l,                                                      *)
(*                                                                           *)
(*        f(s z) = s w   and   f(t z) = t w                                  *)
(*                                                                           *)
(*     for a point z of level 64 of a class a and a point w of level 64 of   *)
(*     the class a [P]^-1.                                                   *)
(*                                                                           *)
(* The main theorems:                                                        *)
(*                                                                           *)
(* - HEEGNER_FERMAT_FROBENIUS: such l and S exist. This is the main theorem  *)
(*   of complex multiplication for the points of level 64, derived from the  *)
(*   congruence of Kronecker and Hasse (HEEGNER_HASSE_CONGRUENCE_1 of        *)
(*   Congruent/hasse_congruence.ml),                                         *)
(*                                                                           *)
(*        2^p (s w - (s z)^p) in Q,     2^p (t w - (t z)^p) in Q             *)
(*                                                                           *)
(*   for p = norm P not dividing 2 N and every prime Q above P. With the     *)
(*   congruence of f at the integer 2 s z and with 2^p = 2 (mod p) it gives  *)
(*   2 (s w - f(s z)) in Q (HFG_FROBENIUS_TRANSFER). The numbers             *)
(*   2 (v - f u), for values u and v of s and t at points of level 64 and    *)
(*   automorphisms f of l over K, are finitely many integers of l; S         *)
(*   consists of the zero ideal and of the primes P below a prime Q that     *)
(*   contains 2 N or one of these numbers that is not zero. S is finite,     *)
(*   since a nonzero integer of a number field lies in primes above only     *)
(*   finitely many primes of a subfield                                      *)
(*   (NUMBER_FIELD_FINITE_PRIMES_BELOW_ELEMENT), and outside S the number    *)
(*   2 (s w - f(s z)) in Q must be zero. No density theorem and no           *)
(*   reciprocity law is used: the statement is about a given f with the      *)
(*   congruence, and Q may be ramified over P.                               *)
(*                                                                           *)
(* - HEEGNER_FERMAT_FROBENIUS_Y0, HEEGNER_FERMAT_FROBENIUS_X0: the points    *)
(*   heegner_y0 N a of E : y^2 = x^3 - x and heegner_x0 N a of               *)
(*   A : y^2 = x^3 + 4 x (Congruent/heegnerfamily.ml) are the images of      *)
(*   (s z,t z) under the maps fermat_psi and fermat_alpha32 of               *)
(*   Elliptic/fermat_quartic.ml, which are given by rational functions over  *)
(*   the prime field. So they are points over l, and f maps the point of     *)
(*   the class a to the point of the class a [P]^-1: the family heegner_y0   *)
(*   has the property heegner_frobenius of Congruent/inputs.ml, with the     *)
(*   same l and S, and the family heegner_x0 has the same property on A      *)
(*   (HEEGNER_Y0_X0_FROBENIUS for both at once).                             *)
(*                                                                           *)
(* - HEEGNER_Y0_GALOIS, HEEGNER_POINTS_Y0: the clause heegner_galois, and    *)
(*   with HEEGNER_Y0_CONJ and HEEGNER_Y0_TWO of Congruent/heegnerfamily.ml   *)
(*                                                                           *)
(*        |- heegner_points heegner_y0                                       *)
(*                                                                           *)
(*   Hence the genus criterion of Tian, Yuan and Zhang for congruent         *)
(*   numbers D = 7 (mod 8) follows from the comparison statement             *)
(*   heegner_comparison for this one family: TYZ7_GENUS_CRITERION of         *)
(*   Congruent/comparison.ml, where HEEGNER_COMPARISON_Y0 is proved.         *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I        *)
(* (1927) (the congruence); B. H. Gross, "Heegner points on X_0(N)", in:     *)
(* Modular forms, Ellis Horwood 1984, (4.2) (the action of the Frobenius     *)
(* elements on Heegner points); S. Lang, Elliptic Functions, chapter 10      *)
(* (the main theorem of complex multiplication from the congruence           *)
(* relation); Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus points    *)
(* and congruent number problem", Asian J. Math. 21 (2017).                  *)
(* ========================================================================= *)

needs "Congruent/hasse_congruence.ml";;
needs "Congruent/heegnerfamily.ml";;
needs "Congruent/galois.ml";;
needs "Congruent/criterion.ml";;
needs "ANT/ray_class_group.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The Frobenius action on the pair of theta coordinates.                    *)
(* ------------------------------------------------------------------------- *)

let heegner_fermat_frobenius = new_definition
 `heegner_fermat_frobenius (N:num) (l:complex->bool)
                           (S:(complex->bool)->bool) <=>
        l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
        FINITE S /\ {Cx(&0)} IN S /\
        (!a z. a IN group_carrier
                     (class_group(ring_of_integers(imq_field N))) /\
               heegner_tau N 1 6 a z
               ==> fermat_s z IN l /\ fermat_t z IN l) /\
        (!P Q f a z w.
             prime_ideal (ring_of_integers(imq_field N)) P /\
             ~(P IN S) /\
             prime(ideal_norm (ring_of_integers(imq_field N)) P) /\
             prime_ideal
              (ring_of_integers(subfield_generated algebraic_numbers l)) Q /\
             P SUBSET Q /\
             f IN group_carrier
                   (galois_group
                     (imq_field N,subfield_generated algebraic_numbers l) I) /\
             (!x. x IN ring_carrier
                        (ring_of_integers
                          (subfield_generated algebraic_numbers l))
                  ==> f x -
                      x pow (ideal_norm (ring_of_integers(imq_field N)) P)
                      IN Q) /\
             a IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
             heegner_tau N 1 6 a z /\
             heegner_tau N 1 6
               (group_mul (class_group(ring_of_integers(imq_field N))) a
                 (group_inv (class_group(ring_of_integers(imq_field N)))
                   (ideal_class (ring_of_integers(imq_field N)) P))) w
             ==> f(fermat_s z) = fermat_s w /\ f(fermat_t z) = fermat_t w)`;;

(* ------------------------------------------------------------------------- *)
(* A nonzero integer x of a number field l lies in prime ideals Q above      *)
(* only finitely many prime ideals of a subfield k: the norm m of the ideal  *)
(* (x) is a nonzero natural number in (x), hence in Q and in the prime of k  *)
(* below Q, and only finitely many primes of k contain m.                    *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FINITE_PRIMES_BELOW_ELEMENT = prove
 (`!(h:A->B) k l x.
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      x IN ring_carrier(ring_of_integers l) /\ ~(x = ring_0 l)
      ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                      ?Q. prime_ideal (ring_of_integers l) Q /\
                          IMAGE h P SUBSET Q /\ x IN Q}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `j = ideal_generated (ring_of_integers l) {x:B}` THEN
  ABBREV_TAC `m = ideal_norm (ring_of_integers l) (j:B->bool)` THEN
  SUBGOAL_THEN `~(m = 0) /\ ring_of_num l m:B IN j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_NORM_POS; IDEAL_NORM_IN_IDEAL; RING_OF_INTEGERS;
      RING_OF_INTEGERS_FINITE_QUOTIENT; RING_IDEAL_IDEAL_GENERATED;
        IDEAL_GENERATED_INC];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{ring_0 k:A} INSERT
    {P | prime_ideal (ring_of_integers k) P /\
         ideal_generated (ring_of_integers k) {ring_of_num k m:A}
         SUBSET P}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; NUMBER_FIELD_FINITE_PRIMES_CONTAINING;
     RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_INC; RING_OF_NUM;
       RING_OF_INTEGERS; NUMBER_FIELD_RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[GSYM SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `P = {ring_0 k:A}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `Q:B->bool`; `{x:B}`]
    IDEAL_GENERATED_MINIMAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for a finite set D of nonzero integers of a finite Galois        *)
(* extension l of Q(sqrt(-N)) inside the algebraic numbers, which is a       *)
(* Galois extension of Q(sqrt(-N)).                                          *)
(* ------------------------------------------------------------------------- *)

let HFG_IMQ_GALOIS = prove
 (`!N. squarefree N ==> galois_extension(imq_field N,algebraic_numbers) I`,
  ASM_SMT_TAC[IMQ_FIELD; imq_field;
    NUMBER_FIELD_GALOIS_EXTENSION_ALGEBRAIC_NUMBERS]);;

let HFG_FINITE_PRIMES_BELOW = prove
 (`!N l D.
      squarefree N /\
      l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
      FINITE D /\
      (!d. d IN D
           ==> d IN ring_carrier
                     (ring_of_integers
                       (subfield_generated algebraic_numbers l)) /\
               ~(d = Cx(&0)))
      ==> FINITE {P | prime_ideal (ring_of_integers(imq_field N)) P /\
                      ?Q d. prime_ideal
                             (ring_of_integers
                               (subfield_generated algebraic_numbers l)) Q /\
                            P SUBSET Q /\ d IN D /\ d IN Q}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGA_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (imq_field N,subfield_generated algebraic_numbers l) I`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS
     (IMAGE
       (\d. {P | prime_ideal (ring_of_integers(imq_field N)) P /\
                 ?Q. prime_ideal
                      (ring_of_integers
                        (subfield_generated algebraic_numbers l)) Q /\
                     IMAGE I P SUBSET Q /\ d IN Q})
       D)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
      NUMBER_FIELD_FINITE_PRIMES_BELOW_ELEMENT; HGA_SUBFIELD_OPS];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE; IMAGE_I] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theta coordinates at the points of level 64. Two points of a class    *)
(* differ by an element of Gamma_0(64), under which s and t are invariant.   *)
(* So the values of s and t at the points of level 64 of all classes are     *)
(* finitely many; they are algebraic numbers and lie in a finite Galois      *)
(* extension of Q(sqrt(-N)).                                                 *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_FERMAT_UNIQUE = prove
 (`!N c z w. squarefree N /\ (N == 7) (mod 8) /\
             c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
             heegner_tau N 1 6 c z /\ heegner_tau N 1 6 c w
             ==> fermat_s w = fermat_s z /\ fermat_t w = fermat_t z`,
  ASM_SMT_TAC[HEEGNER_TAU_UNIQUE_1; FERMAT_THETA_INVARIANT;
    HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

let HFG_FERMAT_VALUES = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> FINITE {x | ?a z. a IN group_carrier
                                   (class_group
                                     (ring_of_integers(imq_field N))) /\
                             heegner_tau N 1 6 a z /\
                             (x = fermat_s z \/ x = fermat_t z)} /\
           {x | ?a z. a IN group_carrier
                            (class_group(ring_of_integers(imq_field N))) /\
                      heegner_tau N 1 6 a z /\
                      (x = fermat_s z \/ x = fermat_t z)}
           SUBSET ring_carrier algebraic_numbers`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\a. fermat_s(@z. heegner_tau N 1 6 a z))
            (group_carrier(class_group(ring_of_integers(imq_field N))))
      UNION
      IMAGE (\a. fermat_t(@z. heegner_tau N 1 6 a z))
            (group_carrier(class_group(ring_of_integers(imq_field N))))` THEN
    ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; HYF_CLASS_GROUP; IN_IMAGE;
      HEEGNER_TAU_FERMAT_UNIQUE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[HEEGNER_TAU_FERMAT_INTEGRAL_1]]);;

let HFG_FERMAT_FIELD = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> ?l. l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
               !a z. a IN group_carrier
                           (class_group(ring_of_integers(imq_field N))) /\
                     heegner_tau N 1 6 a z
                     ==> fermat_s z IN l /\ fermat_t z IN l`,
  ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_FINITE; HFG_IMQ_GALOIS;
    HFG_FERMAT_VALUES]);;

(* ------------------------------------------------------------------------- *)
(* Twice a number of a subfield of the algebraic numbers, and its image      *)
(* under an endomorphism of the subfield.                                    *)
(* ------------------------------------------------------------------------- *)

let HFG_TWICE_CARRIER = prove
 (`!l x. x IN ring_carrier(subfield_generated algebraic_numbers l)
         ==> Cx(&2) * x IN
             ring_carrier(subfield_generated algebraic_numbers l)`,
  ASM_SMT_TAC[RING_MUL; RING_OF_NUM; HGA_SUBFIELD_OPS]);;

let HFG_TWICE_MAP = prove
 (`!l f x. ring_homomorphism
            (subfield_generated algebraic_numbers l,
             subfield_generated algebraic_numbers l) f /\
           x IN ring_carrier(subfield_generated algebraic_numbers l)
           ==> f(Cx(&2) * x) = Cx(&2) * f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPECL
     [`ring_of_num (subfield_generated algebraic_numbers l) 2`; `x:complex`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; HGA_SUBFIELD_OPS]);;

(* ------------------------------------------------------------------------- *)
(* From the congruence of Kronecker and Hasse to the Frobenius action,       *)
(* modulo a prime Q that contains the odd prime number p. Let u and v be     *)
(* numbers of the field with 2 u and 2 v integral, and f an endomorphism of  *)
(* the field with f x = x^p (mod Q) for its integers x. If                   *)
(* 2^p (v - u^p) is in Q, then so is 2 (v - f u): at x = 2 u the congruence  *)
(* of f says that 2 f u - 2^p u^p is in Q, hence 2^p v - 2 f u is, and       *)
(* 2^p v - 2 v is a multiple of p (2 v) by Fermat's theorem.                 *)
(* ------------------------------------------------------------------------- *)

let HFG_FROBENIUS_TRANSFER = prove
 (`!l Q p f u v.
      prime_ideal
       (ring_of_integers(subfield_generated algebraic_numbers l)) Q /\
      prime p /\ ~(p = 2) /\ Cx(&p) IN Q /\
      ring_homomorphism
       (subfield_generated algebraic_numbers l,
        subfield_generated algebraic_numbers l) f /\
      (!x. x IN ring_carrier
                 (ring_of_integers(subfield_generated algebraic_numbers l))
           ==> f x - x pow p IN Q) /\
      u IN ring_carrier(subfield_generated algebraic_numbers l) /\
      v IN ring_carrier(subfield_generated algebraic_numbers l) /\
      algebraic_integer(Cx(&2) * u) /\ algebraic_integer(Cx(&2) * v) /\
      Cx(&2 pow p) * (v - u pow p) IN Q
      ==> Cx(&2) * (v - f u) IN Q`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cong" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  ABBREV_TAC
   `O = ring_carrier
         (ring_of_integers(subfield_generated algebraic_numbers l))` THEN
  SUBGOAL_THEN
   `(!a b:complex. a IN Q /\ b IN Q ==> a - b IN Q) /\
    (!a b:complex. a IN Q /\ b IN O ==> a * b IN Q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub") ASSUME_TAC) THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_RMUL; RING_OF_INTEGERS;
     HGA_SUBFIELD_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. Cx(&n) IN O) /\ (!a b:complex. a IN O /\ b IN O ==> a * b IN O) /\
    Cx(&2) * u IN O /\ Cx(&2) * v IN O`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS; HGA_SUBFIELD_OPS];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ring_of_integers(subfield_generated algebraic_numbers l)`;
        `a:complex`; `b:complex`] RING_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; HGA_SUBFIELD_OPS];
      EXPAND_TAC "O" THEN
      ASM_SIMP_TAC[ALGEBRAIC_INTEGER_SUBFIELD; HFG_TWICE_CARRIER];
      EXPAND_TAC "O" THEN
      ASM_SIMP_TAC[ALGEBRAIC_INTEGER_SUBFIELD; HFG_TWICE_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q1 q2. 2 EXP p + p * 2 * q1 = 2 + p * 2 * q2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `p:num`] FERMAT_LITTLE_PRIME) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_2; DIVIDES_PRIME_PRIME; cong;
      nat_mod] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q1:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[EXP; PRIME_IMP_NZ];
    ALL_TAC] THEN
  REMOVE_THEN "cong" (MP_TAC o SPEC `Cx(&2) * u`) THEN
  MP_TAC(SPECL [`l:complex->bool`; `f:complex->complex`; `u:complex`]
    HFG_TWICE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `Cx(&2) * (v - f u) =
    (Cx(&2 pow p) * (v - u pow p) -
     (Cx(&2) * (f:complex->complex) u - Cx(&2) pow p * u pow p)) -
    (Cx(&p) * ((Cx(&2) * v) * Cx(&q2)) -
     Cx(&p) * ((Cx(&2) * v) * Cx(&q1)))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `2 EXP p + p * 2 * q1 = 2 + p * 2 * q2` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\n:num. Cx(&n)`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_POW; CX_ADD; CX_MUL; CX_POW] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The exceptional set. Let l be a finite Galois extension of Q(sqrt(-N))    *)
(* that contains the values of s and t at the points of level 64, V the set  *)
(* of these values, and D the set of the numbers 2 (v - f u) other than 0,   *)
(* for u and v in V and automorphisms f of l over Q(sqrt(-N)): finitely many *)
(* nonzero integers of l. S consists of the zero ideal and of the primes P   *)
(* of Q(sqrt(-N)) below a prime Q of l that contains 2 N or an element of    *)
(* D. For P outside S and Q above P: 2 N is not in Q, and if                 *)
(* 2 (s w - f(s z)) is in Q for points z and w of level 64, then             *)
(* f(s z) = s w; the same for t.                                             *)
(* ------------------------------------------------------------------------- *)

let HFG_EXCEPTIONAL_SET = prove
 (`!N l. squarefree N /\ (N == 7) (mod 8) /\
         l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
         (!a z. a IN group_carrier
                      (class_group(ring_of_integers(imq_field N))) /\
                heegner_tau N 1 6 a z
                ==> fermat_s z IN l /\ fermat_t z IN l)
         ==> ?S. FINITE S /\ {Cx(&0)} IN S /\
                 !P Q f a b z w.
                    prime_ideal (ring_of_integers(imq_field N)) P /\
                    ~(P IN S) /\
                    prime_ideal
                     (ring_of_integers
                       (subfield_generated algebraic_numbers l)) Q /\
                    P SUBSET Q /\
                    f IN group_carrier
                          (galois_group
                            (imq_field N,
                             subfield_generated algebraic_numbers l) I) /\
                    a IN group_carrier
                          (class_group(ring_of_integers(imq_field N))) /\
                    b IN group_carrier
                          (class_group(ring_of_integers(imq_field N))) /\
                    heegner_tau N 1 6 a z /\ heegner_tau N 1 6 b w
                    ==> ~(Cx(&(2 * N)) IN Q) /\
                        (Cx(&2) * (fermat_s w - f(fermat_s z)) IN Q
                         ==> f(fermat_s z) = fermat_s w) /\
                        (Cx(&2) * (fermat_t w - f(fermat_t z)) IN Q
                         ==> f(fermat_t z) = fermat_t w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGA_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `N:num` HFG_FERMAT_VALUES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `V = {x | ?a z. a IN group_carrier
                         (class_group(ring_of_integers(imq_field N))) /\
                   heegner_tau N 1 6 a z /\
                   (x = fermat_s z \/ x = fermat_t z)}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN V
        ==> x IN ring_carrier(subfield_generated algebraic_numbers l) /\
            Cx(&2) * x IN
            ring_carrier
             (ring_of_integers(subfield_generated algebraic_numbers l))`
  (LABEL_TAC "val") THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(complex->bool)->bool`
     (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL
     [`N:num`; `6`; `a:(complex->bool)->bool`; `z:complex`]
     HEEGNER_TAU_FERMAT_INTEGRAL_1) THEN
    ASM_SMT_TAC[ALGEBRAIC_INTEGER_SUBFIELD; HFG_TWICE_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = {d | ~(d = Cx(&0)) /\
             ?v u f. v IN V /\ u IN V /\
                     f IN group_carrier
                           (galois_group
                             (imq_field N,
                              subfield_generated algebraic_numbers l) I) /\
                     d = Cx(&2) * (v - f u)}` THEN
  EXISTS_TAC
   `{Cx(&0)} INSERT
    {P | prime_ideal (ring_of_integers(imq_field N)) P /\
         ?Q d. prime_ideal
                (ring_of_integers(subfield_generated algebraic_numbers l))
                Q /\
               P SUBSET Q /\ d IN (Cx(&(2 * N)) INSERT D) /\ d IN Q}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN MATCH_MP_TAC HFG_FINITE_PRIMES_BELOW THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\(v,u,f). Cx(&2) * (v - (f:complex->complex) u))
              (V CROSS V CROSS
               group_carrier
                (galois_group
                  (imq_field N,subfield_generated algebraic_numbers l)
                  I))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_GALOIS_GROUP];
        EXPAND_TAC "D" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
                    IN_CROSS] THEN
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS; HGA_SUBFIELD_OPS];
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ] THEN
      ASM_MESON_TAC[SQUAREFREE_IMP_NZ];
      EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `d:complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      REMOVE_THEN "val" (fun th ->
        MP_TAC(SPEC `u:complex` th) THEN MP_TAC(SPEC `v:complex` th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `Cx(&2) * (v - f u) =
        ring_sub (ring_of_integers(subfield_generated algebraic_numbers l))
                 (Cx(&2) * v) ((f:complex->complex)(Cx(&2) * u))`
      SUBST1_TAC THENL
       [MP_TAC(SPECL [`l:complex->bool`; `f:complex->complex`; `u:complex`]
          HFG_TWICE_MAP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[RING_OF_INTEGERS; HGA_SUBFIELD_OPS] THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`I:complex->complex`; `imq_field N`;
          `subfield_generated algebraic_numbers l`; `f:complex->complex`]
         GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]];
    REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:complex->bool`) THEN
  ASM_REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`; FORALL_AND_THM;
    TAUT `p \/ q ==> r <=> (p ==> r) /\ (q ==> r)`; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(COMPLEX_RING
   `Cx(&2) * (x - y) = Cx(&0) ==> y = x`) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `Cx(&2) * (fermat_s w - (f:complex->complex)(fermat_s z))`);
    FIRST_X_ASSUM(MP_TAC o SPEC
     `Cx(&2) * (fermat_t w - (f:complex->complex)(fermat_t z))`)] THEN
  ASM_REWRITE_TAC[] THENL
   [MAP_EVERY EXISTS_TAC
     [`fermat_s w`; `fermat_s z`; `f:complex->complex`];
    MAP_EVERY EXISTS_TAC
     [`fermat_t w`; `fermat_t z`; `f:complex->complex`]] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius action on the theta coordinates. For P outside S of prime   *)
(* norm p: P is not the zero ideal, so a [P]^-1 is a class; p lies in P and  *)
(* in Q; p does not divide 2 N, as 2 N is not in Q, so p is odd; the         *)
(* congruence of Kronecker and Hasse and HFG_FROBENIUS_TRANSFER give         *)
(* 2 (s w - f(s z)) in Q, and the same for t.                                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FERMAT_FROBENIUS = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> ?l S. heegner_fermat_frobenius N l S`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `N:num` HFG_FERMAT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:complex->bool` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HFG_EXCEPTIONAL_SET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `S:(complex->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[heegner_fermat_frobenius] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  ABBREV_TAC `p = ideal_norm (ring_of_integers(imq_field N)) P` THEN
  ABBREV_TAC
   `b = group_mul (class_group(ring_of_integers(imq_field N))) a
         (group_inv (class_group(ring_of_integers(imq_field N)))
           (ideal_class (ring_of_integers(imq_field N)) P))` THEN
  SUBGOAL_THEN
   `b IN group_carrier(class_group(ring_of_integers(imq_field N)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; IDEAL_CLASS_IN_CLASS_GROUP;
     DEDEKIND_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS;
     HGA_IMQ_OPS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`P:complex->bool`; `Q:complex->bool`; `f:complex->complex`;
    `a:(complex->bool)->bool`; `b:(complex->bool)->bool`; `z:complex`;
    `w:complex`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides 2 * N)` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN ASM_SMT_TAC[REAL_OF_NUM_MUL; CX_MUL;
     IN_RING_IDEAL_RMUL; PRIME_IMP_RING_IDEAL; RING_OF_NUM; RING_OF_INTEGERS;
     IDEAL_NORM_IN_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT;
       HGA_IMQ_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(2 divides 2 * N)` THEN REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[HEEGNER_HASSE_CONGRUENCE_1; HEEGNER_TAU_FERMAT_INTEGRAL_1;
    GALOIS_GROUP_RING_HOMOMORPHISM; HFG_FROBENIUS_TRANSFER;
      IDEAL_NORM_IN_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT;
      PRIME_IMP_RING_IDEAL; HGA_IMQ_OPS; RING_OF_INTEGERS;
        HGA_GALOIS_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* The maps of the Fermat quartic to E and A over a subfield l of the        *)
(* algebraic numbers: for s and t in l the points fermat_psi (s,t) and       *)
(* fermat_alpha32 (s,t) are the same over l and over the complex numbers,    *)
(* they are points of the curves over l if (s,t) lies on the quartic, and    *)
(* an endomorphism f of l maps them to the points of (f s,f t).              *)
(* ------------------------------------------------------------------------- *)

let HFG_FERMAT_MAPS = prove
 (`!l s t.
      l subfield_of algebraic_numbers /\ s IN l /\ t IN l
      ==> fermat_psi (subfield_generated algebraic_numbers l) (s,t) =
          fermat_psi complex_ring (s,t) /\
          fermat_alpha32 (subfield_generated algebraic_numbers l) (s,t) =
          fermat_alpha32 complex_ring (s,t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    ALGEBRAIC_NUMBERS_SUBFIELD_GENERATED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_COMPLEX_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`subfield_generated complex_ring l`; `complex_ring`;
    `I:complex->complex`; `s:complex`; `t:complex`] FERMAT_PSI_MAP) THEN
  MP_TAC(ISPECL
   [`subfield_generated complex_ring l`; `complex_ring`;
    `I:complex->complex`; `s:complex`; `t:complex`] FERMAT_ALPHA32_MAP) THEN
  ASM_SIMP_TAC[HGA_EC_MAP_I; I_THM]);;

let HFG_FERMAT_CURVES = prove
 (`!l s t.
      l subfield_of algebraic_numbers /\ s IN l /\ t IN l /\
      fermat_point complex_ring (s,t)
      ==> ec_curve (tyz_curve(subfield_generated algebraic_numbers l))
                   (fermat_psi complex_ring (s,t)) /\
          ec_curve (subfield_generated algebraic_numbers l,
                    Cx(&0),Cx(&0),Cx(&0),Cx(&4),Cx(&0))
                   (fermat_alpha32 complex_ring (s,t))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[HFG_FERMAT_MAPS; FIELD_SUBFIELD_GENERATED;
    FIELD_ALGEBRAIC_NUMBERS; fermat_point; HGA_SUBFIELD_OPS;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; FERMAT_POINT_COMPLEX;
    FERMAT_PSI_CURVE; FERMAT_ALPHA32_CURVE; tyz_curve]);;

let HFG_FERMAT_GALOIS = prove
 (`!l f s t.
      l subfield_of algebraic_numbers /\
      ring_homomorphism
       (subfield_generated algebraic_numbers l,
        subfield_generated algebraic_numbers l) f /\
      s IN l /\ t IN l
      ==> ec_map f (fermat_psi complex_ring (s,t)) =
          fermat_psi complex_ring (f s,f t) /\
          ec_map f (fermat_alpha32 complex_ring (s,t)) =
          fermat_alpha32 complex_ring (f s,f t)`,
  ASM_SMT_TAC[FIELD_SUBFIELD_GENERATED; FIELD_ALGEBRAIC_NUMBERS;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_HOMOMORPHISM_IN_CARRIER;
    HFG_FERMAT_MAPS; FERMAT_PSI_MAP; FERMAT_ALPHA32_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The two families. At a point z of level 64 of a class a, heegner_y0 N a   *)
(* and heegner_x0 N a are the images of the point (s z,t z) of the quartic   *)
(* under fermat_psi and fermat_alpha32. So with l and S as in                *)
(* heegner_fermat_frobenius the points of both families are points over l,   *)
(* and the automorphisms f with the Frobenius congruence at a prime above P  *)
(* map the point of the class a to the point of the class a [P]^-1.          *)
(* ------------------------------------------------------------------------- *)

let HFG_FAMILIES_FERMAT = prove
 (`!N a z. squarefree N /\ (N == 7) (mod 8) /\
           a IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
           heegner_tau N 1 6 a z
           ==> heegner_y0 N a =
               fermat_psi complex_ring (fermat_s z,fermat_t z) /\
               heegner_x0 N a =
               fermat_alpha32 complex_ring (fermat_s z,fermat_t z) /\
               fermat_point complex_ring (fermat_s z,fermat_t z)`,
  ASM_SMT_TAC[HEEGNER_Y0_TAU; HEEGNER_X0_TAU_64; X064_PSI_FERMAT;
    X032_POINT_FERMAT; FERMAT_POINT_THETA; HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

let HFG_FROBENIUS_FAMILIES = prove
 (`!N l S.
      squarefree N /\ (N == 7) (mod 8) /\ heegner_fermat_frobenius N l S
      ==> (!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
               ==> ec_curve
                    (tyz_curve(subfield_generated algebraic_numbers l))
                    (heegner_y0 N a) /\
                   ec_curve
                    (subfield_generated algebraic_numbers l,
                     Cx(&0),Cx(&0),Cx(&0),Cx(&4),Cx(&0))
                    (heegner_x0 N a)) /\
          (!P Q f a.
               prime_ideal (ring_of_integers(imq_field N)) P /\
               ~(P IN S) /\
               prime(ideal_norm (ring_of_integers(imq_field N)) P) /\
               prime_ideal
                (ring_of_integers(subfield_generated algebraic_numbers l))
                Q /\
               P SUBSET Q /\
               f IN group_carrier
                     (galois_group
                       (imq_field N,subfield_generated algebraic_numbers l)
                       I) /\
               (!x. x IN ring_carrier
                          (ring_of_integers
                            (subfield_generated algebraic_numbers l))
                    ==> f x -
                        x pow (ideal_norm (ring_of_integers(imq_field N)) P)
                        IN Q) /\
               a IN group_carrier(class_group(ring_of_integers(imq_field N)))
               ==> ec_map f (heegner_y0 N a) =
                   heegner_y0 N
                     (group_mul (class_group(ring_of_integers(imq_field N))) a
                       (group_inv (class_group(ring_of_integers(imq_field N)))
                         (ideal_class (ring_of_integers(imq_field N)) P))) /\
                   ec_map f (heegner_x0 N a) =
                   heegner_x0 N
                     (group_mul (class_group(ring_of_integers(imq_field N))) a
                       (group_inv (class_group(ring_of_integers(imq_field N)))
                         (ideal_class (ring_of_integers(imq_field N)) P))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_fermat_frobenius] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGA_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[HEEGNER_TAU_EXISTS_1; HFG_FAMILIES_FERMAT; HFG_FERMAT_CURVES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV; IDEAL_CLASS_IN_CLASS_GROUP;
    DEDEKIND_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS;
    HGA_IMQ_OPS; HEEGNER_TAU_EXISTS_1; HFG_FAMILIES_FERMAT; HFG_FERMAT_GALOIS;
    GALOIS_GROUP_RING_HOMOMORPHISM]);;

let HEEGNER_FERMAT_FROBENIUS_Y0 = prove
 (`!N l S. squarefree N /\ (N == 7) (mod 8) /\ heegner_fermat_frobenius N l S
           ==> heegner_frobenius heegner_y0 N l S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HFG_FROBENIUS_FAMILIES) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE (funpow 2 RAND_CONV)
   [heegner_fermat_frobenius]) THEN
  ASM_SIMP_TAC[heegner_frobenius] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(fun ith -> MP_TAC(MATCH_MP ith th))) THEN
  SIMP_TAC[]);;

let HEEGNER_FERMAT_FROBENIUS_X0 = prove
 (`!N l S.
      squarefree N /\ (N == 7) (mod 8) /\ heegner_fermat_frobenius N l S
      ==> (!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
               ==> ec_curve
                    (subfield_generated algebraic_numbers l,
                     Cx(&0),Cx(&0),Cx(&0),Cx(&4),Cx(&0))
                    (heegner_x0 N a)) /\
          (!P Q f a.
               prime_ideal (ring_of_integers(imq_field N)) P /\
               ~(P IN S) /\
               prime(ideal_norm (ring_of_integers(imq_field N)) P) /\
               prime_ideal
                (ring_of_integers(subfield_generated algebraic_numbers l))
                Q /\
               P SUBSET Q /\
               f IN group_carrier
                     (galois_group
                       (imq_field N,subfield_generated algebraic_numbers l)
                       I) /\
               (!x. x IN ring_carrier
                          (ring_of_integers
                            (subfield_generated algebraic_numbers l))
                    ==> f x -
                        x pow (ideal_norm (ring_of_integers(imq_field N)) P)
                        IN Q) /\
               a IN group_carrier(class_group(ring_of_integers(imq_field N)))
               ==> ec_map f (heegner_x0 N a) =
                   heegner_x0 N
                     (group_mul (class_group(ring_of_integers(imq_field N))) a
                       (group_inv (class_group(ring_of_integers(imq_field N)))
                         (ideal_class (ring_of_integers(imq_field N)) P))))`,
  ASM_SMT_TAC[HFG_FROBENIUS_FAMILIES]);;

let HEEGNER_Y0_X0_FROBENIUS = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> ?l S.
             heegner_frobenius heegner_y0 N l S /\
             (!a. a IN group_carrier
                        (class_group(ring_of_integers(imq_field N)))
                  ==> ec_curve
                       (subfield_generated algebraic_numbers l,
                        Cx(&0),Cx(&0),Cx(&0),Cx(&4),Cx(&0))
                       (heegner_x0 N a)) /\
             (!P Q f a.
                  prime_ideal (ring_of_integers(imq_field N)) P /\
                  ~(P IN S) /\
                  prime(ideal_norm (ring_of_integers(imq_field N)) P) /\
                  prime_ideal
                   (ring_of_integers(subfield_generated algebraic_numbers l))
                   Q /\
                  P SUBSET Q /\
                  f IN group_carrier
                        (galois_group
                          (imq_field N,subfield_generated algebraic_numbers l)
                          I) /\
                  (!x. x IN ring_carrier
                             (ring_of_integers
                               (subfield_generated algebraic_numbers l))
                       ==> f x -
                           x pow (ideal_norm (ring_of_integers(imq_field N)) P)
                           IN Q) /\
                  a IN group_carrier
                        (class_group(ring_of_integers(imq_field N)))
                  ==> ec_map f (heegner_x0 N a) =
                      heegner_x0 N
                       (group_mul (class_group(ring_of_integers(imq_field N)))
                         a
                         (group_inv
                           (class_group(ring_of_integers(imq_field N)))
                           (ideal_class (ring_of_integers(imq_field N)) P))))`,
  ASM_SMT_TAC[HEEGNER_FERMAT_FROBENIUS; HEEGNER_FERMAT_FROBENIUS_Y0;
    HEEGNER_FERMAT_FROBENIUS_X0]);;

(* ------------------------------------------------------------------------- *)
(* The clause (gal) of heegner_points for the family of level 64, and the    *)
(* theorem heegner_points heegner_y0 with the point (1,0) of order 2.        *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_Y0_GALOIS = prove
 (`!N. squarefree N /\ (N == 7) (mod 8) ==> heegner_galois heegner_y0 N`,
  ASM_SMT_TAC[HEEGNER_Y0_X0_FROBENIUS; heegner_galois]);;

let HEEGNER_POINTS_Y0 = prove
 (`heegner_points heegner_y0`,
  ASM_SMT_TAC[heegner_points; TYZ_CURVE_ORDER_2_POINT; HEEGNER_Y0_GALOIS;
    HEEGNER_Y0_CONJ; HEEGNER_Y0_TWO]);;
