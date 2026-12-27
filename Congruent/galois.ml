(* ========================================================================= *)
(* The Galois action on a family of points indexed by ideal classes.         *)
(*                                                                           *)
(* Let N = 7 (mod 8) be squarefree, K = Q(sqrt(-N)) inside the complex       *)
(* numbers (imq_field N), Cl its ideal class group, and y N a, a in Cl, a    *)
(* family of points of E: y^2 = x^3 - x with coordinates in a finite Galois  *)
(* extension l of K inside the algebraic numbers. Suppose                    *)
(* heegner_frobenius y N l S: for every prime P of K of degree one outside   *)
(* the finite set S, every prime Q of l above P and every automorphism f of  *)
(* l over K with f x = x^N(P) (mod Q) for all integers x of l, f maps y N a  *)
(* to y N (a [P]^-1). This is the main theorem of complex multiplication     *)
(* for Heegner points in the form of the congruence of Kronecker and Hasse   *)
(* (B. Gross, "Heegner points on X_0(N)", (4.2)). Then:                      *)
(*                                                                           *)
(* - every automorphism f of l over K acts on the family by a translation    *)
(*   of the index: f(y N a) = y N (a b) for a class b                        *)
(*   (HEEGNER_GALOIS_TRANSLATION);                                           *)
(*                                                                           *)
(* - if l' is a finite Galois extension of K containing l and sqrt d, d a    *)
(*   divisor of N with d = 1 (mod 4), then for f in Gal(l'/K) the class b    *)
(*   can be taken with f(sqrt d) = chi_d(b) sqrt d, chi_d the genus          *)
(*   character of d (HEEGNER_GALOIS_CHARACTER);                              *)
(*                                                                           *)
(* - the sum of the y N a over all classes a (heegner_trace y N) is a        *)
(*   point of E over K (HEEGNER_TRACE_RATIONAL).                             *)
(*                                                                           *)
(* These are the properties of the Galois action used for the genus          *)
(* criterion of Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus points  *)
(* and congruent number problem", Asian J. Math. 21 (2017).                  *)
(*                                                                           *)
(* The proof uses no class field theory. By the Frobenius density theorem    *)
(* in the form NUMBER_FIELD_FROBENIUS_PRIME_NORM, f is a power g^n of an     *)
(* automorphism g with the Frobenius congruence at a prime Q above a         *)
(* nonzero prime P of degree one, P outside S and of norm q > 2 d            *)
(* (HGA_FROBENIUS_POWER). The restriction of g to l has the congruence at    *)
(* Q INTER l (HGA_CONGRUENCE_RESTRICTION), so g translates the family by     *)
(* [P]^-1 and f by [P]^-n (HGA_EC_MAP_POW). By Euler's criterion             *)
(* g(sqrt d) = (d/q) sqrt d (HGA_SQRT_CONGRUENCE, HGA_FROBENIUS_SQRT), and   *)
(* (d/q) = (q/d) = chi_d([P]) by the reciprocity law, as d = 1 (mod 4)       *)
(* (HGA_RECIPROCITY, GENUS_CHARACTER_VALUE); chi_d is a character with       *)
(* values 1 and -1 (HGA_SIGN_CHARACTER_POW). For the trace: an automorphism  *)
(* of l over K translates the index of the summands, so it fixes the sum     *)
(* over the class group (HGP_SUM_SUBGROUP_FIXED of                           *)
(* Congruent/genuspoints.ml), and a point of E over l fixed by the Galois    *)
(* group of l over K is a point over K (HGA_FIXED_POINT_RATIONAL).           *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

needs "Library/jacobi.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/quadratic_genus.ml";;
needs "ANT/frobenius_prime_norm.ml";;
needs "ANT/genus_characters.ml";;
needs "Congruent/inputs.ml";;
needs "Congruent/imqfield.ml";;
needs "Congruent/genuspoints.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Subfields of the algebraic numbers: operations and towers.                *)
(* ------------------------------------------------------------------------- *)

let HGA_SUBFIELD_OPS = prove
 (`!s. ring_0 (subfield_generated algebraic_numbers s) = Cx(&0) /\
       ring_1 (subfield_generated algebraic_numbers s) = Cx(&1) /\
       ring_neg (subfield_generated algebraic_numbers s) = (--) /\
       ring_add (subfield_generated algebraic_numbers s) = (+) /\
       ring_mul (subfield_generated algebraic_numbers s) = ( * ) /\
       ring_sub (subfield_generated algebraic_numbers s) = (-) /\
       ring_pow (subfield_generated algebraic_numbers s) = (pow) /\
       ring_of_num (subfield_generated algebraic_numbers s) =
       (\n. Cx(&n)) /\
       ring_of_int (subfield_generated algebraic_numbers s) =
       (\n. Cx(real_of_int n))`,
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
              RING_POW_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED; ALGEBRAIC_NUMBERS;
              ALGEBRAIC_NUMBERS_ARITH]);;

let HGA_IMQ_OPS = prove
 (`!N. ring_0 (imq_field N) = Cx(&0) /\
       ring_1 (imq_field N) = Cx(&1) /\
       ring_neg (imq_field N) = (--) /\
       ring_add (imq_field N) = (+) /\
       ring_mul (imq_field N) = ( * ) /\
       ring_sub (imq_field N) = (-) /\
       ring_pow (imq_field N) = (pow) /\
       ring_of_num (imq_field N) = (\n. Cx(&n)) /\
       ring_of_int (imq_field N) = (\n. Cx(real_of_int n))`,
  REWRITE_TAC[HGP_IMQ_OPS]);;

let HGA_SUBFIELD_TOWER = prove
 (`!(r:A ring) s t.
        s subfield_of r /\ t subfield_of r /\ t SUBSET s
        ==> t subfield_of subfield_generated r s /\
            subfield_generated (subfield_generated r s) t =
            subfield_generated r t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ;
               SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
  AP_TERM_TAC THEN ASM SET_TAC[]);;

let HGA_GALOIS_SUBFIELD = prove
 (`!N l. squarefree N /\
         l IN finite_galois_subfields(imq_field N,algebraic_numbers) I
         ==> l subfield_of algebraic_numbers /\
             ring_carrier(imq_field N) SUBSET l /\
             ring_carrier(subfield_generated algebraic_numbers l) = l /\
             field(subfield_generated algebraic_numbers l) /\
             number_field(subfield_generated algebraic_numbers l) /\
             finite_extension
              (imq_field N,subfield_generated algebraic_numbers l) I /\
             galois_extension
              (imq_field N,subfield_generated algebraic_numbers l) I`,
  ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I;
    FINITE_SUBEXTENSION_NUMBER_FIELD; IMQ_FIELD; FIELD_ALGEBRAIC_NUMBERS]);;

(* ------------------------------------------------------------------------- *)
(* Square roots under a Frobenius congruence: if s^2 = t^2 = d in an         *)
(* integral domain and t = s^q modulo a proper ideal containing the odd      *)
(* prime q, q not dividing d, then t = (d/q) s (Euler's criterion).          *)
(* ------------------------------------------------------------------------- *)

let HGA_SQRT_CONGRUENCE = prove
 (`!(r:A ring) Q q d s t.
        integral_domain r /\ proper_ideal r Q /\
        prime q /\ ~(q = 2) /\ ~(q divides d) /\
        ring_of_num r q IN Q /\
        s IN ring_carrier r /\ t IN ring_carrier r /\
        ring_pow r s 2 = ring_of_num r d /\
        ring_pow r t 2 = ring_of_num r d /\
        ring_sub r t (ring_pow r s q) IN Q
        ==> t = ring_mul r (ring_of_int r (jacobi(d,q))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QGN_SQRT_CONGRUENCE THEN
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; num_divides; JACOBI_EULER; JACOBI_CASES;
    JACOBI_EQ_0; COPRIME_SYM; PRIME_COPRIME_EQ; INT_CONG_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an element of a Galois group: on a family of points that it     *)
(* translates, on an element that it multiplies by an integer; a character   *)
(* with values +-1 on the powers of an inverse.                              *)
(* ------------------------------------------------------------------------- *)

let HGA_EC_MAP_I = prove
 (`!p:(A#A)option. ec_map I p = p`,
  MATCH_ACCEPT_TAC IMQ_EC_MAP_I);;

let HGA_EC_MAP_O = prove
 (`!(f:B->C) (g:A->B) p. ec_map (f o g) p = ec_map f (ec_map g p)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; o_THM]);;

let HGA_EC_MAP_POW = prove
 (`!(h:A->B) k l (C:K group) (y:K->(B#B)option) f c n.
        c IN group_carrier C /\
        (!a. a IN group_carrier C ==> ec_map f (y a) = y(group_mul C a c))
        ==> !a. a IN group_carrier C
                ==> ec_map (group_pow (galois_group(k,l) h) f n) (y a) =
                    y(group_mul C a (group_pow C c n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[group_pow; GALOIS_GROUP; HGA_EC_MAP_I;
    GROUP_MUL_RID; HGA_EC_MAP_O; GROUP_MUL; GROUP_POW; GROUP_POW_ADD;
    GROUP_POW_1; GROUP_MUL_ASSOC]);;

let HGA_GALOIS_POW_SCALAR = prove
 (`!(h:A->B) k l f s j n.
        f IN group_carrier(galois_group(k,l) h) /\ s IN ring_carrier l /\
        f s = ring_mul l (ring_of_int l j) s
        ==> group_pow (galois_group(k,l) h) f n s =
            ring_mul l (ring_of_int l (j pow n)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[group_pow; GALOIS_GROUP; I_THM; INT_POW; RING_OF_INT_1;
               RING_MUL_LID; o_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT]) THEN
  REWRITE_TAC[RING_OF_INT_MUL] THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

let HGA_SIGN_CHARACTER_POW = prove
 (`!(G:A group) (chi:A->int) x n.
        (!a. a IN group_carrier G ==> chi a = &1 \/ chi a = -- &1) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> chi(group_mul G a b) = chi a * chi b) /\
        x IN group_carrier G
        ==> chi(group_pow G (group_inv G x) n) = chi x pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(chi:A->int)(group_inv G x) = chi x` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_LINV];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[group_pow; GROUP_ID; GROUP_MUL_LID];
    ASM_SIMP_TAC[group_pow; INT_POW; GROUP_INV; GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius congruence in a number field: its effect on a square root   *)
(* of an integer, and its restriction to a normal subfield.                  *)
(* ------------------------------------------------------------------------- *)

let HGA_FROBENIUS_SQRT = prove
 (`!(l:A ring) Q f q d s.
        field l /\ prime_ideal (ring_of_integers l) Q /\
        prime q /\ ~(q = 2) /\ ~(q divides d) /\ ring_of_num l q IN Q /\
        ring_homomorphism(l,l) f /\
        s IN ring_carrier l /\ ring_pow l s 2 = ring_of_num l d /\
        ring_sub l (f s) (ring_pow l s q) IN Q
        ==> f s = ring_mul l (ring_of_int l (jacobi(d,q))) s`,
  ASM_SMT_TAC[HGA_SQRT_CONGRUENCE; RING_OF_INTEGERS;
    INTEGRAL_DOMAIN_RING_OF_INTEGERS; PRIME_IMP_PROPER_IDEAL;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM; QGN_SQRT_INTEGER;
    RING_OF_INT_OF_NUM; RING_HOMOMORPHISM_IN_CARRIER]);;

let HGA_CONGRUENCE_RESTRICTION = prove
 (`!(h:A->B) k l s p Q f n.
        number_field l /\ galois_extension(k,l) h /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
        normal_extension(k,subfield_generated l s) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (f x) (ring_pow l x n) IN Q)
        ==> (\x. if x IN s then f x else x) IN
            group_carrier(galois_group(k,subfield_generated l s) h) /\
            prime_ideal (ring_of_integers(subfield_generated l s))
                        (Q INTER s) /\
            IMAGE h p SUBSET Q INTER s /\
            (!x. x IN ring_carrier(ring_of_integers(subfield_generated l s))
                 ==> ring_sub l (f x) (ring_pow l x n) IN Q INTER s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `(f:B->B) x`;
                 `ring_pow (subfield_generated l (s:B->bool)) x n`]
        RING_SUB) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED;
                  RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ASM_SMT_TAC[RING_POW; RING_POW_SUBFIELD_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the Galois group of an extension of number fields is a   *)
(* power of an automorphism with the Frobenius congruence at a prime above   *)
(* a nonzero prime of degree one, outside a given finite set and of norm     *)
(* above a given bound.                                                      *)
(* ------------------------------------------------------------------------- *)

let HGA_FROBENIUS_POWER = prove
 (`!(h:A->B) k l f S m.
        number_field k /\ number_field l /\ galois_extension(k,l) h /\
        f IN group_carrier(galois_group(k,l) h) /\ FINITE S
        ==> ?p Q g n.
               prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(p IN S) /\
               prime(ideal_norm (ring_of_integers k) p) /\
               m < ideal_norm (ring_of_integers k) p /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
               g IN group_carrier(galois_group(k,l) h) /\
               (!x. x IN ring_carrier(ring_of_integers l)
                    ==> ring_sub l (g x)
                         (ring_pow l x (ideal_norm (ring_of_integers k) p))
                        IN Q) /\
               f = group_pow (galois_group(k,l) h) g n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`;
    `{ring_0 k:A} INSERT
     (S UNION {P | prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k:A}) /\
                   ideal_norm (ring_of_integers k) P <= m})`]
   NUMBER_FIELD_FROBENIUS_PRIME_NORM) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION;
    NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM; IN_INSERT; IN_UNION;
    IN_ELIM_THM; DE_MORGAN_THM] THEN
  ASM_SMT_TAC[NOT_LE; NUMBER_FIELD_FROBENIUS_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The action of an automorphism over Q(sqrt(-N)) on the family and on the   *)
(* square roots of the divisors d = 1 (mod 4) of N.                          *)
(* ------------------------------------------------------------------------- *)

let HGA_RECIPROCITY = prove
 (`!N d q. squarefree N /\ d divides N /\ (d == 1) (mod 4) /\
           prime q /\ 2 * d < q
           ==> ~(d = 0) /\ ODD d /\ ~(q = 2) /\ ~(q divides d) /\
               coprime(q,d) /\ jacobi(d,q) = jacobi(q,d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_IMP_NZ; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. d = 4 * k + 1` (X_CHOOSE_TAC `k:num`) THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD d /\ EVEN((d - 1) DIV 2)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH;
      ARITH_RULE `((4 * k + 1) - 1) DIV 2 = 2 * k`; EVEN_MULT];
    UNDISCH_THEN `d = 4 * k + 1` (K ALL_TAC)] THEN
  SUBGOAL_THEN `~(q = 2) /\ ~(q divides d)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
  MP_TAC(SPECL [`q:num`; `d:num`] JACOBI_RECIPROCITY) THEN
  MP_TAC(SPEC `q:num` PRIME_ODD) THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[INT_POW_NEG; EVEN_MULT; INT_POW_ONE; INT_MUL_LID]);;

let HEEGNER_GALOIS_CHARACTER = prove
 (`!y N l S l' d f.
        squarefree N /\ (N == 7) (mod 8) /\ heegner_frobenius y N l S /\
        l' IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
        l SUBSET l' /\ d divides N /\ (d == 1) (mod 4) /\
        Cx(sqrt(&d)) IN l' /\
        f IN group_carrier
              (galois_group
                (imq_field N,subfield_generated algebraic_numbers l') I)
        ==> ?b. b IN group_carrier
                      (class_group(ring_of_integers(imq_field N))) /\
                (!a. a IN group_carrier
                           (class_group(ring_of_integers(imq_field N)))
                     ==> ec_map f (y N a) =
                         y N (group_mul
                               (class_group(ring_of_integers(imq_field N)))
                               a b)) /\
                f(Cx(sqrt(&d))) =
                Cx(real_of_int(genus_character (imq_field N) d b)) *
                Cx(sqrt(&d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_frobenius] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGA_GALOIS_SUBFIELD) THEN
  MP_TAC(SPECL [`N:num`; `l':complex->bool`] HGA_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `N:num` IMQ_FIELD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `imq_field N`;
    `subfield_generated algebraic_numbers l'`; `f:complex->complex`;
    `S:(complex->bool)->bool`; `2 * d`] HGA_FROBENIUS_POWER) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMAGE_I] THEN
  MAP_EVERY X_GEN_TAC
   [`p:complex->bool`; `Q':complex->bool`; `g:complex->complex`;
    `n:num`] THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers(imq_field N)) p` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGA_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `imq_field N`;
    `subfield_generated algebraic_numbers l'`; `l:complex->bool`;
    `p:complex->bool`; `Q':complex->bool`; `g:complex->complex`;
    `q:num`] HGA_CONGRUENCE_RESTRICTION) THEN
  ASM_SIMP_TAC[IMAGE_I; GALOIS_IMP_NORMAL_EXTENSION; HGA_SUBFIELD_TOWER] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
        ==> ec_map (g:complex->complex)
             ((y:num->((complex->bool)->bool)->(complex#complex)option)
              N a) =
            y N (group_mul (class_group(ring_of_integers(imq_field N))) a
                  (group_inv (class_group(ring_of_integers(imq_field N)))
                    (ideal_class (ring_of_integers(imq_field N)) p)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(complex->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:complex->bool`; `Q' INTER l:complex->bool`;
      `\x:complex. if x IN l then g x else x`;
      `a:(complex->bool)->bool`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; HGA_SUBFIELD_OPS];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:(complex->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(y:num->((complex->bool)->bool)->(complex#complex)option)
                N a`,`P:(complex#complex)option`) THEN
      ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; tyz_curve;
        ec_curve]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_class (ring_of_integers(imq_field N)) p IN
    group_carrier(class_group(ring_of_integers(imq_field N)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_CLASS_IN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS;
                 PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_pow (class_group(ring_of_integers(imq_field N)))
     (group_inv (class_group(ring_of_integers(imq_field N)))
       (ideal_class (ring_of_integers(imq_field N)) p)) n` THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_INV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HGA_EC_MAP_POW THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `genus_character (imq_field N) d
     (group_pow (class_group(ring_of_integers(imq_field N)))
       (group_inv (class_group(ring_of_integers(imq_field N)))
        (ideal_class (ring_of_integers(imq_field N)) p)) n) =
    jacobi(d,q) pow n`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`class_group(ring_of_integers(imq_field N))`;
      `genus_character (imq_field N) d`;
      `ideal_class (ring_of_integers(imq_field N)) p`; `n:num`]
     HGA_SIGN_CHARACTER_POW) THEN
    ASM_SIMP_TAC[GENUS_CHARACTER_MUL; GENUS_CHARACTER_VALUE;
      PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  UNDISCH_THEN `jacobi (d,q) = jacobi (q,d)` (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `imq_field N`;
    `subfield_generated algebraic_numbers l'`; `g:complex->complex`;
    `Cx(sqrt(&d))`; `jacobi(d,q)`; `n:num`] HGA_GALOIS_POW_SCALAR) THEN
  ASM_SMT_TAC[HGA_SUBFIELD_OPS; HGA_FROBENIUS_SQRT; IDEAL_NORM_IN_IDEAL;
    RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS;
    HGA_IMQ_OPS; GALOIS_GROUP_RING_HOMOMORPHISM; QGN_SQRT_INTEGER;
    RING_OF_INT_OF_NUM; CX_POW; SQRT_POW_2]);;

let HEEGNER_GALOIS_TRANSLATION = prove
 (`!y N l S f.
        squarefree N /\ (N == 7) (mod 8) /\ heegner_frobenius y N l S /\
        f IN group_carrier
              (galois_group
                (imq_field N,subfield_generated algebraic_numbers l) I)
        ==> ?b. b IN group_carrier
                      (class_group(ring_of_integers(imq_field N))) /\
                !a. a IN group_carrier
                          (class_group(ring_of_integers(imq_field N)))
                    ==> ec_map f (y N a) =
                        y N (group_mul
                              (class_group(ring_of_integers(imq_field N)))
                              a b)`,
  ASM_SMT_TAC[HEEGNER_GALOIS_CHARACTER; DIVIDES_1; SQRT_1;
    CONG_REFL; heegner_frobenius; HGA_GALOIS_SUBFIELD; RING_1;
    HGA_SUBFIELD_OPS]);;

(* ------------------------------------------------------------------------- *)
(* The trace over the class group: translation of the summation index, and   *)
(* descent to Q(sqrt(-N)).                                                   *)
(* ------------------------------------------------------------------------- *)

let HGA_GROUP_SUM_TRANSLATE = prove
 (`!(G:A group) (C:K group) (y:K->A) b.
        abelian_group G /\ b IN group_carrier C
        ==> group_sum G (group_carrier C) (\a. y(group_mul C a b)) =
            group_sum G (group_carrier C) y`,
  MATCH_ACCEPT_TAC GROUP_SUM_RIGHT_TRANSLATE);;

let HGA_FIXED_POINT_RATIONAL = prove
 (`!N l P.
        squarefree N /\
        l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
        ec_curve (tyz_curve(subfield_generated algebraic_numbers l)) P /\
        (!f. f IN group_carrier
                   (galois_group
                     (imq_field N,subfield_generated algebraic_numbers l) I)
             ==> ec_map f P = P)
        ==> ec_curve (tyz_curve(imq_field N)) P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC_ALL HGA_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[IMAGE_I; EXTENSION; IN_FIXED_FIELD] THEN DISCH_TAC THEN
  SPEC_TAC(`P:(complex#complex)option`,`P:(complex#complex)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; tyz_curve;
              ec_curve; option_INJ; PAIR_EQ; HGA_SUBFIELD_OPS;
              HGA_IMQ_OPS] THEN
  ASM_SMT_TAC[]);;

let HEEGNER_TRACE_RATIONAL = prove
 (`!y N. squarefree N /\ (N == 7) (mod 8) /\ heegner_galois y N
        ==> ec_curve (tyz_curve(imq_field N)) (heegner_trace y N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_galois] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [heegner_frobenius]) THEN
  MATCH_MP_TAC HGA_FIXED_POINT_RATIONAL THEN
  EXISTS_TAC `l:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_NUMBERS_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[HGA_GALOIS_SUBFIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(SPEC_ALL TYZ_CURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ec_group(tyz_curve complex_ring)`;
    `class_group(ring_of_integers(imq_field N))`;
    `ec_curve(tyz_curve(subfield_generated algebraic_numbers l))`;
    `group_carrier(class_group(ring_of_integers(imq_field N)))`;
    `(y:num->((complex->bool)->bool)->(complex#complex)option) N`]
   HGP_SUM_SUBGROUP_FIXED) THEN
  ASM_SMT_TAC[heegner_trace; HGP_TYZ_GROUP; CARRIER_SUBGROUP_OF; IN;
    FINITE_CLASS_GROUP; IMQ_FIELD; HEEGNER_GALOIS_TRANSLATION;
    HGP_TYZ_EC_MAP_HOMOMORPHISM; GALOIS_GROUP_RING_MONOMORPHISM]);;
