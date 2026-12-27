(* ========================================================================= *)
(* Sums over the classes of binary quadratic forms of level M with values in *)
(* an abelian group, and the Hecke correspondence at the prime 3: a relation *)
(* of degree 4 at 3 for a map on the upper half-plane gives a relation       *)
(* between its sums over the classes of the discriminants -9 d and -d.       *)
(*                                                                           *)
(* The forms (a,b,c), the sets heegner_forms M D b0, their classes           *)
(* heegner_classes M D b0 under Gamma_0(M) and the roots form_root are those *)
(* of Modular/heegner_forms.ml; the four neighbours hecke3_forms q of a form *)
(* q, the forms with the roots 3 z and (z + j) / 3, j = 0, 1, 2, for the     *)
(* root z of q, are those of Modular/heegner_hecke.ml. The sums are taken in *)
(* an abelian group G, written multiplicatively (group_sum); the value of a  *)
(* map f on the upper half-plane at a class c is its value at the root of    *)
(* the form CHOICE c, and the sums are twisted by a genus character: the     *)
(* term of the class c is f(form_root(CHOICE c)) to the power                *)
(* form_genus_character d (CHOICE c).                                        *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HEEGNER_CLASS_GROUP_SUM_REPRESENTATIVES: for a map f that is invariant  *)
(*     under Gamma_0(M), the twisted sum over the classes of                 *)
(*     heegner_forms M D b0 is the twisted sum over any set of               *)
(*     representatives of the classes.                                       *)
(*   HEEGNER_CLASSES_HECKE_3: let 4 | M, 3 not dividing M, d squarefree and  *)
(*     d = 3 (mod 4), and let f be invariant under Gamma_0(M) with           *)
(*     f(3 z) f(z / 3) f((z + 1) / 3) f((z + 2) / 3) = 1 for all z in the    *)
(*     upper half-plane. If the genus character of d is 1 on                 *)
(*     heegner_forms M (-d) b0, then the twisted sum over the classes of     *)
(*     heegner_forms M (-9 d) (3 b0) is the inverse of the sum over the      *)
(*     classes of heegner_forms M (-d) b0.                                   *)
(*                                                                           *)
(* Proof of the second. Let R be a set of representatives of the classes of  *)
(* discriminant -d. The neighbours of the forms of R that are not divisible  *)
(* by 3, together with the forms 3 q, q in R, are representatives of the     *)
(* classes of discriminant -9 d (HHS_REPRESENTATIVES; by the theorems on the *)
(* fibres of the correspondence in Modular/heegner_hecke.ml, and because the *)
(* neighbours of equivalent forms are equivalent, HHS_NEIGHBOUR_SUBST). The  *)
(* relation for f, taken at the roots of the forms of R and multiplied over  *)
(* R, is a product over the pairs (q,n) of a form q of R and a neighbour n   *)
(* of q. The pairs with n not divisible by 3 give the sum S' of f over the   *)
(* representatives of the first kind. The pairs with n divisible by 3 are    *)
(* fibred over R, by the form q0 of R with n equivalent to 3 q0, with fibres *)
(* of 1 + (-d / 3) elements on which f has the value at the root of q0; they *)
(* give the sum S of f over R to the power 1 + (-d / 3)                      *)
(* (HHS_GROUP_SUM_FIBRES). So S' S^(1 + (-d / 3)) = 1 (HHS_PRIMITIVE_SUM).   *)
(* The character of d is 1 on the representatives of the first kind and      *)
(* (3 / d) = (-d / 3) on those of the second kind, and the root of 3 q is    *)
(* the root of q: the twisted sum is S' S^(-d / 3) = S^(-1).                 *)
(*                                                                           *)
(* This is the action of the Hecke operator T_3 on the Heegner divisors, for *)
(* a map on the classes: Gross, Kohnen and Zagier, "Heegner points and       *)
(* derivatives of L-series. II" (the divisors of the discriminants D and     *)
(* 9 D); see also Zagier, "Modular points, modular curves, modular surfaces  *)
(* and modular forms".                                                       *)
(* ========================================================================= *)

needs "Modular/heegner_hecke.ml";;
needs "Modular/heegner_classes.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Sums in an abelian group: a constant summand, and a sum over a set that   *)
(* is fibred over another set with fibres of constant size.                  *)
(* ------------------------------------------------------------------------- *)

let HHS_GROUP_SUM_CONST = prove
 (`!(G:A group) (s:K->bool) x.
        abelian_group G /\ FINITE s /\ x IN group_carrier G
        ==> group_sum G s (\i. x) = group_pow G x (CARD s)`,
  MESON_TAC[GROUP_SUM_CONST]);;

let HHS_GROUP_SUM_FIBRES = prove
 (`!(G:A group) (r:K->L->bool) s t (h:K->A) (g:L->A) k.
        abelian_group G /\ FINITE s /\ FINITE t /\
        (!y. y IN t ==> g y IN group_carrier G) /\
        (!x. x IN s ==> ?!y. y IN t /\ r x y) /\
        (!x y. x IN s /\ y IN t /\ r x y ==> h x = g y) /\
        (!y. y IN t ==> CARD {x | x IN s /\ r x y} = k)
        ==> group_sum G s h = group_pow G (group_sum G t g) k`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (s:K->bool)
      (\x. group_sum G (t:L->bool)
             (\y. if r x y then (g:L->A) y else group_id G))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM GROUP_SUM_RESTRICT_SET] THEN
    UNDISCH_TAC `!x:K. x IN s ==> ?!y:L. y IN t /\ r x y` THEN
    DISCH_THEN(MP_TAC o SPEC `x:K`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:L` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    SUBGOAL_THEN `{y:L | y IN t /\ r (x:K) y} = {y}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_SING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `s:K->bool`; `t:L->bool`;
    `\(x:K) (y:L). if r x y then (g:L->A) y else group_id G`]
   ABELIAN_GROUP_SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (t:L->bool) (\y. group_pow G ((g:L->A) y) k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_SUM_RESTRICT_SET; HHS_GROUP_SUM_CONST;
      FINITE_RESTRICT];
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_POW; FINITE_RESTRICT]]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the classes is the sum over any set of representatives.      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASS_GROUP_SUM_REPRESENTATIVES = prove
 (`!(G:A group) M d0 D b0 (f:complex->A) R.
        abelian_group G /\ ~(M = 0) /\ D < &0 /\ ODD d0 /\ squarefree d0 /\
        (!z. z IN upper_halfplane ==> f z IN group_carrier G) /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        R SUBSET heegner_forms M D b0 /\
        (!q. q IN heegner_forms M D b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> group_sum G (heegner_classes M D b0)
              (\c. group_zpow G (f(form_root(CHOICE c)))
                                (form_genus_character d0 (CHOICE c))) =
            group_sum G R
              (\q. group_zpow G (f(form_root q))
                                (form_genus_character d0 q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_REPRESENTATIVES_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `q IN heegner_forms M D b0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HEEGNER_CLASSES_CHOICE_CHARACTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC HEEGNER_CLASSES_CHOICE_ROOT THEN
  MAP_EVERY EXISTS_TAC [`D:int`; `b0:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of forms: the root of t q for t > 0 is the root of q, and 3 q   *)
(* is a form of level M, discriminant 9 D and class 3 b0 exactly when q is   *)
(* one of discriminant D and class b0 (3 not dividing M). The roots of the   *)
(* forms of level M and the values at them of the maps invariant under       *)
(* Gamma_0(M).                                                               *)
(* ------------------------------------------------------------------------- *)

let HHS_FORM_ROOT_SCALE = prove
 (`!t a b c.
        &0 < t /\ &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> form_root(t * a,t * b,t * c) = form_root(a,b,c)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FORM_ROOT_UNIQUE THEN
  MP_TAC(SPEC_ALL FORM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[INT_LT_MUL; int_mul_th;
    CX_MUL] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

let HHS_FORM_ROOT_HEEGNER = prove
 (`!M D b0 q.
        D < &0 /\ q IN heegner_forms M D b0
        ==> form_root q IN upper_halfplane`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_HEEGNER_FORMS; FORM_ROOT]);;

let HHS_FORM_ROOT_INVARIANT = prove
 (`!M D b0 (f:complex->A) g q.
        D < &0 /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        g IN congruence_subgroup_0 M /\ q IN heegner_forms M D b0
        ==> f(form_root(form_subst g q)) = f(form_root q)`,
  REPLICATE_TAC 5 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[IN_HEEGNER_FORMS; FORM_ROOT_SUBST_INVARIANT;
    SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let HHS_HEEGNER_FORMS_SCALE = prove
 (`!M D b0 a b c.
        coprime(M,3)
        ==> ((&3 * a,&3 * b,&3 * c) IN heegner_forms M (&9 * D) (&3 * b0) <=>
             (a,b,c) IN heegner_forms M D b0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_HEEGNER_FORMS; num_coprime; GSYM INT_OF_NUM_MUL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((&M:int) divides &3 * a <=> (&M:int) divides a) /\
    ((&3 * b:int == &3 * b0) (mod (&2 * &M)) <=>
     (b == b0) (mod (&2 * &M)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [POP_ASSUM MP_TAC THEN MP_TAC(CONJUNCT1 HK3_COPRIME_3) THEN
    SPEC_TAC(`&3:int`,`n:int`) THEN SPEC_TAC(`&2:int`,`k:int`) THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_ARITH
     `(&0 < &3 * a <=> &0 < (a:int)) /\
      ((&3 * b) pow 2 - &4 * (&3 * a) * &3 * c = &9 * D <=>
       b pow 2 - &4 * a * c = (D:int))`]]);;

(* ------------------------------------------------------------------------- *)
(* Equivalence under Gamma_0(M), written ?g. g IN congruence_subgroup_0 M /\ *)
(* q' = form_subst g q, is the equality of the orbits. The neighbours of     *)
(* equivalent forms are equivalent (the matrix x g, for x in Gamma_0(M) and  *)
(* g one of the four matrices of the neighbours, is g' x' with g' one of the *)
(* four and x' in Gamma_0(M): the Hermite normal form); divisibility by 3 is *)
(* a property of the class; 3 q and 3 q' are equivalent iff q and q' are.    *)
(* ------------------------------------------------------------------------- *)

let HHS_ORBIT_MAP = prove
 (`!M. ?orb:int#int#int->(int#int#int->bool).
        !q q'. (?g. g IN congruence_subgroup_0 M /\ q' = form_subst g q) <=>
               orb q = orb q'`,
  GEN_TAC THEN
  EXISTS_TAC
   `\q. {form_subst x q | x | x IN congruence_subgroup_0 M}` THEN
  SIMP_TAC[FORM_SUBST_ORBIT_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let HHS_REPRESENTATIVES_ALT = prove
 (`!M D b0 R.
        R SUBSET heegner_forms M D b0
        ==> ((!q. q IN heegner_forms M D b0
                  ==> ?!q'. q' IN R /\
                            ?g. g IN congruence_subgroup_0 M /\
                                q' = form_subst g q) <=>
             (!q. q IN heegner_forms M D b0
                  ==> ?q'. q' IN R /\
                           ?g. g IN congruence_subgroup_0 M /\
                               q' = form_subst g q) /\
             (!q q'. q IN R /\ q' IN R /\
                     (?g. g IN congruence_subgroup_0 M /\
                          q' = form_subst g q)
                     ==> q' = q))`,
  ASM_SMT_TAC[HHS_ORBIT_MAP]);;

let HHS_NEIGHBOUR_SUBST = prove
 (`!M g q n.
        coprime(M,3) /\ g IN congruence_subgroup_0 M /\
        n IN hecke3_forms (form_subst g q)
        ==> ?n0 x. n0 IN hecke3_forms q /\ x IN congruence_subgroup_0 M /\
                   n = form_subst x n0`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`; `q0:int#int#int`;
    `n:int#int#int`] THEN
  REWRITE_TAC[HK3_HECKE3_FORMS_SUBST; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              num_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int` (X_CHOOSE_THEN `j:int`
     STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL
   [`M:num`; `p * e:int`; `q * f - p * j:int`; `r * e:int`;
    `s * f - r * j:int`] HK3_HERMITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [HK3_INT_RING_TAC;
      UNDISCH_TAC `(&M:int) divides r` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':int` (X_CHOOSE_THEN `f':int`
   (X_CHOOSE_THEN `j':int` (X_CHOOSE_THEN `p':int` (X_CHOOSE_THEN `q':int`
     (X_CHOOSE_THEN `r':int` (X_CHOOSE_THEN `s':int`
       STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`form_subst (ring_mat2 e' (--j') (&0) f') q0`;
    `ring_mat2 p' q' r' s':int^2^2`] THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  ASM_SMT_TAC[FORM_SUBST_MUL; INTEGER_MATRIX_MUL_MAT2]);;

let HHS_NEIGHBOUR_EQUIVALENT = prove
 (`!M q q' n'.
        coprime(M,3) /\
        (?g. g IN congruence_subgroup_0 M /\ q' = form_subst g q) /\
        n' IN hecke3_forms q'
        ==> ?n. n IN hecke3_forms q /\
                ?g. g IN congruence_subgroup_0 M /\ n' = form_subst g n`,
  MESON_TAC[HHS_NEIGHBOUR_SUBST]);;

let HHS_DIVISIBLE_SUBST_LEMMA_1 = prove
 (`!g q. (?a b c. q = (&3 * a,&3 * b,&3 * c))
         ==> ?a b c. form_subst g q = (&3 * a,&3 * b,&3 * c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `?a' b' c':int. form_subst g (a,b,c) = (a',b',c')`
  MP_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[HK3_SUBST_3]);;

let HHS_DIVISIBLE_SUBST = prove
 (`!M q q'.
        (?g. g IN congruence_subgroup_0 M /\ q' = form_subst g q)
        ==> ((?a b c. q' = (&3 * a,&3 * b,&3 * c)) <=>
             (?a b c. q = (&3 * a,&3 * b,&3 * c)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?h. h IN congruence_subgroup_0 M /\ q:int#int#int = form_subst h q'`
  MP_TAC THENL
   [ASM_SMT_TAC[HHS_ORBIT_MAP];
    POP_ASSUM MP_TAC THEN MESON_TAC[HHS_DIVISIBLE_SUBST_LEMMA_1]]);;

let HHS_SCALE_EQUIVALENT = prove
 (`!M a b c a' b' c'.
        (?g. g IN congruence_subgroup_0 M /\
             (&3 * a',&3 * b',&3 * c') =
             form_subst g (&3 * a,&3 * b,&3 * c)) <=>
        (?g. g IN congruence_subgroup_0 M /\
             (a',b',c') = form_subst g (a,b,c))`,
  ASM_SMT_TAC[HK3_SUBST_3]);;

(* ------------------------------------------------------------------------- *)
(* The two theorems on the neighbours that are not divisible by 3, with the  *)
(* equivalences in the form above.                                           *)
(* ------------------------------------------------------------------------- *)

let HHS_PRIMITIVE_EXISTS = prove
 (`!M d b0 q'.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        q' IN heegner_forms M (-- &9 * &d) (&3 * b0) /\
        ~(?a b c. q' = (&3 * a,&3 * b,&3 * c))
        ==> ?q n. q IN heegner_forms M (-- &d) b0 /\ n IN hecke3_forms q /\
                  ?g. g IN congruence_subgroup_0 M /\ q' = form_subst g n`,
  ASM_SMT_TAC[HECKE3_FORMS_PRIMITIVE_EXISTS]);;

let HHS_PRIMITIVE_UNIQUE = prove
 (`!M d b0 q1 q2 n1 n2.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        q1 IN heegner_forms M (-- &d) b0 /\ q2 IN heegner_forms M (-- &d) b0 /\
        n1 IN hecke3_forms q1 /\ n2 IN hecke3_forms q2 /\
        ~(?a b c. n1 = (&3 * a,&3 * b,&3 * c)) /\
        (?g. g IN congruence_subgroup_0 M /\ n2 = form_subst g n1)
        ==> (?g. g IN congruence_subgroup_0 M /\ q2 = form_subst g q1) /\
            (q2 = q1 ==> n2 = n1)`,
  ASM_SMT_TAC[HECKE3_FORMS_PRIMITIVE_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the classes of discriminant -9 d from representatives  *)
(* of the classes of discriminant -d: the neighbours, not divisible by 3, of *)
(* the forms of R, and the forms 3 q, q in R.                                *)
(* ------------------------------------------------------------------------- *)

let HHS_REPRESENTATIVES = prove
 (`!M d b0 R.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        R SUBSET heegner_forms M (-- &d) b0 /\
        (!q. q IN heegner_forms M (-- &d) b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> ({n | ?q. q IN R /\ n IN hecke3_forms q /\
                      ~(?a b c. n = (&3 * a,&3 * b,&3 * c))} UNION
             {(&3 * a,&3 * b,&3 * c) | (a,b,c) IN R}) SUBSET
            heegner_forms M (-- &9 * &d) (&3 * b0) /\
            (!q. q IN heegner_forms M (-- &9 * &d) (&3 * b0)
                 ==> ?!q'. q' IN
                           ({n | ?q. q IN R /\ n IN hecke3_forms q /\
                                     ~(?a b c. n = (&3 * a,&3 * b,&3 * c))}
                            UNION {(&3 * a,&3 * b,&3 * c) | (a,b,c) IN R}) /\
                           ?g. g IN congruence_subgroup_0 M /\
                               q' = form_subst g q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  ASM_SIMP_TAC[HHS_REPRESENTATIVES_ALT] THEN STRIP_TAC THEN
  ABBREV_TAC
   `R9 = {n | ?q. q IN R /\ n IN hecke3_forms q /\
                  ~(?a b c. n = (&3 * a,&3 * b,&3 * c))} UNION
         {(&3 * a,&3 * b,&3 * c) | (a,b,c) IN R}` THEN
  SUBGOAL_THEN
   `!n. n IN R9 <=>
        (?q. q IN R /\ n IN hecke3_forms q /\
             ~(?a b c. n = (&3 * a,&3 * b,&3 * c))) \/
        (?a b c. (a,b,c) IN R /\ n = (&3 * a,&3 * b,&3 * c))`
  ASSUME_TAC THENL
   [EXPAND_TAC "R9" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN R ==> q IN heegner_forms M (-- &d) b0`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `n:int#int#int` THEN
    ASM_REWRITE_TAC[INT_ARITH `-- &9 * &d:int = &9 * -- &d`] THEN
    STRIP_TAC THENL
     [MATCH_MP_TAC HECKE3_FORMS THEN EXISTS_TAC `q:int#int#int` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[HHS_HEEGNER_FORMS_SCALE]];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[HHS_REPRESENTATIVES_ALT] THEN
  MP_TAC(SPECL [`M:num`; `d:num`; `b0:int`] HHS_PRIMITIVE_EXISTS) THEN
  MP_TAC(SPECL [`M:num`; `d:num`; `b0:int`] HHS_PRIMITIVE_UNIQUE) THEN
  MP_TAC(SPEC `M:num` HHS_NEIGHBOUR_EQUIVALENT) THEN
  MP_TAC(SPEC `M:num` HHS_DIVISIBLE_SUBST) THEN
  MP_TAC(SPEC `M:num` HHS_SCALE_EQUIVALENT) THEN
  MP_TAC(SPECL [`M:num`; `-- &d:int`; `b0:int`] HHS_HEEGNER_FORMS_SCALE) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `congruence_subgroup_0 M`)) (concl th)))) THEN
  X_CHOOSE_THEN `orb:int#int#int->(int#int#int->bool)`
   (fun th -> REWRITE_TAC[th]) (SPEC `M:num` HHS_ORBIT_MAP) THEN
  ASM_REWRITE_TAC[INT_ARITH `-- &9 * &d:int = &9 * -- &d`] THEN
  MAP_EVERY (fun s -> DISCH_THEN(LABEL_TAC s))
   ["R1"; "R2"; "H"; "S"; "D"; "A"; "PU"; "PE"] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q':int#int#int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?a b c. q' = (&3 * a:int,&3 * b:int,&3 * c:int)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
       (X_CHOOSE_THEN `c:int` SUBST_ALL_TAC))) THEN
      SUBGOAL_THEN
       `?a0 b1 c0. (a0,b1,c0) IN R /\
                   (orb:int#int#int->(int#int#int->bool)) (a,b,c) =
                   orb (a0,b1,c0)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `(&3 * a0:int,&3 * b1:int,&3 * c0:int)` THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`a0:int`; `b1:int`; `c0:int`] THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "PE" (MP_TAC o SPEC `q':int#int#int`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:int#int#int`
       (X_CHOOSE_THEN `n:int#int#int` STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "R1" (MP_TAC o SPEC `q:int#int#int`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q0:int#int#int` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "A" (MP_TAC o SPECL
       [`q0:int#int#int`; `q:int#int#int`; `n:int#int#int`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n0:int#int#int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `n0:int#int#int` THEN ASM_REWRITE_TAC[] THEN
      DISJ1_TAC THEN EXISTS_TAC `q0:int#int#int` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "D" (MP_TAC o SPECL
       [`n0:int#int#int`; `q':int#int#int`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r1:int#int#int`; `r2:int#int#int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `q2:int#int#int` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `b2:int` (X_CHOOSE_THEN `c2:int`
     STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `q1:int#int#int` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `b1:int` (X_CHOOSE_THEN `c1:int`
     STRIP_ASSUME_TAC)))) THENL
   [REMOVE_THEN "PU" (MP_TAC o SPECL
     [`q1:int#int#int`; `q2:int#int#int`; `r1:int#int#int`;
      `r2:int#int#int`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
    REMOVE_THEN "R2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "D" (MP_TAC o SPECL [`r1:int#int#int`; `r2:int#int#int`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REMOVE_THEN "D" (MP_TAC o SPECL [`r1:int#int#int`; `r2:int#int#int`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    UNDISCH_TAC
     `(orb:int#int#int->(int#int#int->bool)) r1 = orb r2` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "R2" (MP_TAC o SPECL
     [`(a1:int,b1:int,c1:int)`; `(a2:int,b2:int,c2:int)`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[PAIR_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The relation summed over a set R of representatives. The sum of f over    *)
(* the roots of all neighbours of the forms of R is the identity. The pairs  *)
(* (q,n) with n not divisible by 3 give the sum over the neighbours of that  *)
(* kind (a neighbour not divisible by 3 belongs to one form of R only); the  *)
(* pairs with n divisible by 3 are fibred over R by "n is equivalent to      *)
(* 3 q0", with fibres of 1 + (-d / 3) elements on which f takes the value at *)
(* the root of q0.                                                           *)
(* ------------------------------------------------------------------------- *)

let HHS_FINITE_HECKE3_FORMS = prove
 (`!q. FINITE(hecke3_forms q)`,
  REWRITE_TAC[FORALL_PAIR_THM; hecke3_forms; FINITE_INSERT; FINITE_EMPTY]);;

let HHS_PRIMITIVE_SUM = prove
 (`!(G:A group) M d b0 (f:complex->A) R.
        abelian_group G /\ 4 divides M /\ coprime(M,3) /\
        squarefree d /\ (d == 3) (mod 4) /\
        (!z. z IN upper_halfplane ==> f z IN group_carrier G) /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        (!z. z IN upper_halfplane
             ==> group_mul G (f(Cx(&3) * z))
                   (group_sum G (0..2) (\j. f((z + Cx(&j)) / Cx(&3)))) =
                 group_id G) /\
        R SUBSET heegner_forms M (-- &d) b0 /\
        (!q. q IN heegner_forms M (-- &d) b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> group_mul G
              (group_sum G
                 {n | ?q. q IN R /\ n IN hecke3_forms q /\
                          ~(?a b c. n = (&3 * a,&3 * b,&3 * c))}
                 (\n. f(form_root n)))
              (group_pow G (group_sum G R (\q. f(form_root q)))
                 (if 3 divides d then 1 else if (d == 2) (mod 3) then 2
                  else 0)) =
            group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cl")
       (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "rel")
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))))))))) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `-- &d:int < &0 /\ &9 * -- &d:int < &0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(R:int#int#int->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HEEGNER_CLASSES_REPRESENTATIVES_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN R ==> q IN heegner_forms M (-- &d) b0`
   (LABEL_TAC "sub")
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q n. q IN R /\ n IN hecke3_forms q
          ==> n IN heegner_forms M (&9 * -- &d) (&3 * b0)`
   (LABEL_TAC "N9")
  THENL
   [ASM_SMT_TAC[HECKE3_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. q IN heegner_forms M (-- &d) b0
         ==> (f:complex->A)(form_root q) IN group_carrier G) /\
    (!n. n IN heegner_forms M (&9 * -- &d) (&3 * b0)
         ==> (f:complex->A)(form_root n) IN group_carrier G)`
   (CONJUNCTS_THEN2 (LABEL_TAC "cl1") (LABEL_TAC "cl9"))
  THENL
   [ASM_SIMP_TAC[HHS_FORM_ROOT_HEEGNER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN R
        ==> group_sum G (hecke3_forms q) (\n. (f:complex->A)(form_root n)) =
            group_id G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:int,b:int,c:int) IN heegner_forms M (-- &d) b0`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_HEEGNER_FORMS; HECKE3_FORMS_SUM; FORM_ROOT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `R:int#int#int->bool`; `hecke3_forms`;
    `\(q:int#int#int) (n:int#int#int). (f:complex->A)(form_root n)`]
   ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[HHS_FINITE_HECKE3_FORMS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_EQ_ID] THEN
  SUBGOAL_THEN
   `(\(i:int#int#int,j:int#int#int). (f:complex->A)(form_root j)) =
    (\p. f(form_root(SND p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!q q'. q IN heegner_forms M (&9 * -- &d) (&3 * b0) /\
           (?g. g IN congruence_subgroup_0 M /\ q' = form_subst g q)
           ==> (f:complex->A)(form_root q') = f(form_root q)`
  MP_TAC THENL
   [ASM_SMT_TAC[HHS_FORM_ROOT_INVARIANT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `d:num`; `b0:int`; `R:int#int#int->bool`]
    HECKE3_FORMS_IMPRIMITIVE_COUNT) THEN
  MP_TAC(SPECL [`M:num`; `d:num`; `b0:int`] HHS_PRIMITIVE_UNIQUE) THEN
  MP_TAC(SPEC `M:num` HHS_DIVISIBLE_SUBST) THEN
  MP_TAC(SPEC `M:num` HHS_SCALE_EQUIVALENT) THEN
  MP_TAC(SPECL [`M:num`; `-- &d:int`; `b0:int`] HHS_HEEGNER_FORMS_SCALE) THEN
  MP_TAC(SPECL [`M:num`; `-- &d:int`; `b0:int`; `R:int#int#int->bool`]
    HHS_REPRESENTATIVES_ALT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "rep" (MP_TAC o GEN_REWRITE_RULE I [th])) THEN
  ASM_REWRITE_TAC[] THEN
  X_CHOOSE_THEN `orb:int#int#int->(int#int#int->bool)`
   (fun th -> REWRITE_TAC[th]) (SPEC `M:num` HHS_ORBIT_MAP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "R1") (LABEL_TAC "R2")) THEN
  MAP_EVERY (fun s -> DISCH_THEN(LABEL_TAC s))
   ["H"; "S"; "D"; "PU"; "CNT"; "INV"] THEN
  CONV_TAC SYM_CONV THEN
  ABBREV_TAC
   `P1 = {q,n | q IN R /\ n IN hecke3_forms q /\
                ~(?a b c. n = (&3 * a:int,&3 * b:int,&3 * c:int))}` THEN
  ABBREV_TAC
   `P2 = {q,n | q IN R /\ n IN hecke3_forms q /\
                ?a b c. n = (&3 * a:int,&3 * b:int,&3 * c:int)}` THEN
  SUBGOAL_THEN
   `FINITE {i,j | i IN (R:int#int#int->bool) /\ j IN hecke3_forms i}`
  MP_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; HHS_FINITE_HECKE3_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i,j | i IN R /\ j IN hecke3_forms i} =
    (P1:(int#int#int)#(int#int#int)->bool) UNION P2`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_ELIM_PAIR_THM] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_UNION] THEN STRIP_TAC THEN
  SUBGOAL_THEN `DISJOINT (P1:(int#int#int)#(int#int#int)->bool) P2`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER;
                NOT_IN_EMPTY; IN_ELIM_PAIR_THM] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\p:(int#int#int)#(int#int#int). (f:complex->A)(form_root(SND p))`;
    `P1:(int#int#int)#(int#int#int)->bool`;
    `P2:(int#int#int)#(int#int#int)->bool`] ABELIAN_GROUP_SUM_UNION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "P1" THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [SUBGOAL_THEN
     `{n | ?q. q IN R /\ n IN hecke3_forms q /\
               ~(?a b c. n = (&3 * a:int,&3 * b:int,&3 * c:int))} =
      IMAGE SND (P1:(int#int#int)#(int#int#int)->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "P1" THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      X_GEN_TAC `n:int#int#int` THEN
      GEN_REWRITE_TAC RAND_CONV [EXISTS_PAIR_THM] THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM; UNWIND_THM1];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P1" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HHS_GROUP_SUM_FIBRES THEN
  EXISTS_TAC
   `\(p:(int#int#int)#(int#int#int)) (q0:int#int#int).
        (orb:int#int#int->(int#int#int->bool))
          ((\(a,b,c). (&3 * a,&3 * b,&3 * c)) q0) = orb(SND p)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    EXPAND_TAC "P2" THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int#int#int`; `n:int#int#int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `c:int`
       SUBST_ALL_TAC))))) THEN
    SUBGOAL_THEN `(a:int,b:int,c:int) IN heegner_forms M (-- &d) b0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [REMOVE_THEN "R1" (MP_TAC o SPEC `(a:int,b:int,c:int)`) THEN
      ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[]];
    EXPAND_TAC "P2" THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int#int#int`; `n:int#int#int`] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a0:int`; `b1:int`; `c0:int`] THEN STRIP_TAC THEN
    REMOVE_THEN "INV" (MP_TAC o SPECL
     [`(&3 * a0:int,&3 * b1:int,&3 * c0:int)`; `n:int#int#int`]) THEN
    ASM_SMT_TAC[HHS_FORM_ROOT_SCALE; IN_HEEGNER_FORMS];
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a0:int`; `b1:int`; `c0:int`] THEN DISCH_TAC THEN
    REMOVE_THEN "CNT" (MP_TAC o SPECL [`a0:int`; `b1:int`; `c0:int`]) THEN
    ANTS_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN EXPAND_TAC "P2" THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The relation between the sums over the classes of discriminants -9 d and  *)
(* -d. With S the sum of f over a set R of representatives of the classes of *)
(* discriminant -d and S' the sum over the neighbours of the forms of R that *)
(* are not divisible by 3: the twisted sum over the classes of discriminant  *)
(* -9 d is S' S^(3 / d), because the character is 1 on those neighbours and  *)
(* (3 / d) on the forms 3 q; and S' = S^(-(1 + (-d / 3))), (3 / d) =         *)
(* (-d / 3).                                                                 *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASSES_HECKE_3 = prove
 (`!(G:A group) M d b0 (f:complex->A).
        abelian_group G /\ 4 divides M /\ coprime(M,3) /\
        squarefree d /\ (d == 3) (mod 4) /\
        (!z. z IN upper_halfplane ==> f z IN group_carrier G) /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        (!z. z IN upper_halfplane
             ==> group_mul G (f(Cx(&3) * z))
                   (group_sum G (0..2) (\j. f((z + Cx(&j)) / Cx(&3)))) =
                 group_id G) /\
        (!q. q IN heegner_forms M (-- &d) b0
             ==> form_genus_character d q = &1)
        ==> group_sum G (heegner_classes M (-- &9 * &d) (&3 * b0))
              (\c. group_zpow G (f(form_root(CHOICE c)))
                                (form_genus_character d (CHOICE c))) =
            group_inv G
             (group_sum G (heegner_classes M (-- &d) b0)
                (\c. group_zpow G (f(form_root(CHOICE c)))
                                  (form_genus_character d (CHOICE c))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cl")
       (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "rel")
         (LABEL_TAC "chi"))))))))) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD d` ASSUME_TAC THENL
   [MATCH_MP_TAC HK3_ODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `-- &d:int < &0 /\ -- &9 * &d:int < &0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `-- &d:int`; `b0:int`]
    HEEGNER_CLASSES_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:int#int#int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
  SUBGOAL_THEN `FINITE(R:int#int#int->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HEEGNER_CLASSES_REPRESENTATIVES_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN R ==> q IN heegner_forms M (-- &d) b0`
   (LABEL_TAC "sub")
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL HHS_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `N3 = {n | ?q. q IN R /\ n IN hecke3_forms q /\
                  ~(?a b c. n = (&3 * a:int,&3 * b:int,&3 * c:int))}` THEN
  ABBREV_TAC
   `R3 = {(&3 * a:int,&3 * b:int,&3 * c:int) | (a,b,c) IN R}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub9") (LABEL_TAC "rep9")) THEN
  MP_TAC(ISPECL
   [`G:A group`; `M:num`; `d:num`; `-- &d:int`; `b0:int`; `f:complex->A`;
    `R:int#int#int->bool`] HEEGNER_CLASS_GROUP_SUM_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `M:num`; `d:num`; `-- &9 * &d:int`; `&3 * b0:int`;
    `f:complex->A`; `(N3:int#int#int->bool) UNION R3`]
   HEEGNER_CLASS_GROUP_SUM_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `FINITE(N3:int#int#int->bool) /\ FINITE(R3:int#int#int->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; HEEGNER_CLASSES_REPRESENTATIVES_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (N3:int#int#int->bool) R3` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N3"; "R3"] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. q IN R ==> (f:complex->A)(form_root q) IN group_carrier G) /\
    (!n. n IN N3 UNION R3 ==> (f:complex->A)(form_root n) IN group_carrier G)`
   (CONJUNCTS_THEN2 (LABEL_TAC "cl1") (LABEL_TAC "cl9"))
  THENL
   [ASM_SMT_TAC[HHS_FORM_ROOT_HEEGNER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\q. group_zpow G ((f:complex->A)(form_root q))
                      (form_genus_character d q)`;
    `N3:int#int#int->bool`; `R3:int#int#int->bool`]
   ABELIAN_GROUP_SUM_UNION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_sum G N3
     (\q. group_zpow G ((f:complex->A)(form_root q))
                       (form_genus_character d q)) =
    group_sum G N3 (\n. f(form_root n))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `n:int#int#int` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `form_genus_character d n = &1` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN EXPAND_TAC "N3" THEN
     ASM_SMT_TAC[FORM_GENUS_CHARACTER_HECKE_3];
      ASM_SMT_TAC[GROUP_ZPOW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G R3
     (\q. group_zpow G ((f:complex->A)(form_root q))
                       (form_genus_character d q)) =
    group_zpow G (group_sum G R (\q. f(form_root q))) (int_jacobi(&3,&d))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `R3 = IMAGE (\(a:int,b:int,c:int). (&3 * a,&3 * b,&3 * c)) R`
    SUBST1_TAC THENL
     [EXPAND_TAC "R3" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G R
       (\q. group_zpow G ((f:complex->A)(form_root q))
                         (int_jacobi(&3,&d)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
      ASM_SMT_TAC[FORM_GENUS_CHARACTER_SCALE; HHS_FORM_ROOT_SCALE;
        IN_HEEGNER_FORMS];
      ASM_SIMP_TAC[ABELIAN_GROUP_SUM_ZPOW; FINITE_RESTRICT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_JACOBI_3] THEN
  MP_TAC(SPEC_ALL HHS_PRIMITIVE_SUM) THEN
  ASM_SMT_TAC[GROUP_SUM; GROUP_RINV_EQ; GROUP_POW; GROUP_ZPOW_POW;
    GROUP_ZPOW_ADD; GROUP_ZPOW_MINUS1]);;
