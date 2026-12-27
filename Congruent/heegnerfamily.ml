(* ========================================================================= *)
(* The Heegner points of level 64 on E : y^2 = x^3 - x and of level 32 on    *)
(* A : y^2 = x^3 + 4 x for the maximal order of Q(sqrt(-N)), N = 7 (mod 8)   *)
(* squarefree, as families indexed by the ideal classes.                     *)
(*                                                                           *)
(* Let O be the ring of integers of K = Q(sqrt(-N)) (imq_field N), Cl its    *)
(* class group, and pp = (2, (1 + sqrt(-N))/2) the prime above 2 of          *)
(* Congruent/heegnertau.ml (heegner_pp N 1). A point of (k,c), for a class   *)
(* c, is a point z of the upper half-plane with heegner_tau N 1 k c z: it    *)
(* represents the Heegner point (O, pp^k, c) of X_0(2^k). With the maps      *)
(* x064_psi : X_0(64) -> E and x032_point : X_0(32) -> A of                  *)
(* Congruent/modparam.ml:                                                    *)
(*                                                                           *)
(*   heegner_y0 N c   x064_psi z for a point z of (6,c), a point of E;       *)
(*   heegner_x0 N c   x032_point z for a point z of (5,c), a point of A.     *)
(*                                                                           *)
(* The points of (k,c) exist and form one orbit of Gamma_0(2^k), on which    *)
(* the maps are constant, so the choice of z does not matter:                *)
(*                                                                           *)
(* - heegner_y0 N c = x064_psi z at EVERY point z of (6,c), and              *)
(*   heegner_x0 N c = x032_point z at every point z of (5,c)                 *)
(*   (HEEGNER_Y0_TAU, HEEGNER_X0_TAU); the points lie on the curves          *)
(*   (HEEGNER_Y0_CURVE);                                                     *)
(* - a point z of (6,c) is a point of (5,c), and 2 z is a point of           *)
(*   (5, c [pp]^-1) (HEEGNER_X0_TAU_64). As the 2-isogeny phihat : E -> A    *)
(*   (ec_isog2 complex_ring (Cx(&0),--Cx(&1))) maps x064_psi z to            *)
(*   x032_point z + x032_point(2 z),                                         *)
(*                                                                           *)
(*      phihat(heegner_y0 N c) = heegner_x0 N c + heegner_x0 N (c [pp]^-1)   *)
(*                                                                           *)
(*   (HEEGNER_Y0_ISOGENY);                                                   *)
(* - complex conjugation. If z is a point of (k,c), then -cnj z has the      *)
(*   conjugate image, and its image 1/(2^k cnj z) under the Fricke           *)
(*   involution w |-> -1/(2^k w) is a point of (k, [pp]^k c^-1). The         *)
(*   involution acts on E as u |-> -u + (1,0) and on A as u |-> -u + (2,4):  *)
(*                                                                           *)
(*      cnj(heegner_y0 N c) = -heegner_y0 N ([pp]^6 c^-1) + (1,0)            *)
(*      cnj(heegner_x0 N c) = -heegner_x0 N ([pp]^5 c^-1) + (2,4)            *)
(*                                                                           *)
(*   (HEEGNER_Y0_CNJ, HEEGNER_X0_CNJ).                                       *)
(*                                                                           *)
(* Two of the three clauses of heegner_points (Congruent/inputs.ml) for the  *)
(* family heegner_y0 follow:                                                 *)
(*                                                                           *)
(* - HEEGNER_Y0_CONJ: heegner_conj (1,0) heegner_y0 N, with the class        *)
(*   s = [pp]^3, as [pp]^6 = s^2; the point (1,0) of E has order 2           *)
(*   (TYZ_CURVE_ORDER_2_POINT).                                              *)
(* - HEEGNER_Y0_TWO: heegner_two heegner_y0 N, with the prime pp. This is    *)
(*   HEEGNER_TWO_OF_ISOGENY, for any family y on E and x on A with           *)
(*   phihat(y a) = x a + x (a p^-1), p the class of a prime above 2: phihat  *)
(*   maps the difference of the sum of the y u and the sum of the y (p u),   *)
(*   u running over the squares T of Cl, to                                  *)
(*                                                                           *)
(*      (sum x u + sum x (u p^-1)) - (sum x (p u) + sum x u) = O,            *)
(*                                                                           *)
(*   because u |-> u p^2 permutes T and (u p^2) p^-1 = p u                   *)
(*   (HYF_SQUARES_KERNEL, for abelian groups in general). The kernel of      *)
(*   phihat is {O, (0,0)}, so the difference is a point of order 1 or 2.     *)
(*                                                                           *)
(* Sources: B. H. Gross, "Heegner points on X_0(N)", in: Modular forms,      *)
(* Ellis Horwood 1984 (the points (O, n, [a]); the action of the Fricke      *)
(* involution and of complex conjugation on them); Y. Tian, X. Yuan and      *)
(* S. Zhang, "Genus periods, genus points and congruent number problem",     *)
(* Asian J. Math. 21 (2017) (Heegner points on the congruent number curve,   *)
(* complex conjugation, and the sums over the squares of the class group).   *)
(* ========================================================================= *)

needs "Congruent/heegnertau.ml";;
needs "Congruent/modparam.ml";;
needs "Congruent/genuspoints.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two families.                                                         *)
(* ------------------------------------------------------------------------- *)

let heegner_y0 = new_definition
 `heegner_y0 (N:num) (c:(complex->bool)->bool) =
        x064_psi(@z. heegner_tau N 1 6 c z)`;;

let heegner_x0 = new_definition
 `heegner_x0 (N:num) (c:(complex->bool)->bool) =
        x032_point(@z. heegner_tau N 1 5 c z)`;;

(* ------------------------------------------------------------------------- *)
(* The class group of Q(sqrt(-N)): it is a finite abelian group, and the     *)
(* class of a prime ideal above 2 is one of its elements.                    *)
(* ------------------------------------------------------------------------- *)

let HYF_CLASS_GROUP = prove
 (`!N. squarefree N
       ==> abelian_group(class_group(ring_of_integers(imq_field N))) /\
           FINITE(group_carrier
                   (class_group(ring_of_integers(imq_field N))))`,
  ASM_SMT_TAC[IMQ_FIELD; ABELIAN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS;
    FINITE_CLASS_GROUP]);;

let HYF_PRIME_TWO_CLASS = prove
 (`!N P. squarefree N /\
         prime_ideal (ring_of_integers(imq_field N)) P /\ Cx(&2) IN P
         ==> ideal_class (ring_of_integers(imq_field N)) P IN
             group_carrier(class_group(ring_of_integers(imq_field N)))`,
  ASM_SMT_TAC[IMQ_FIELD; IDEAL_CLASS_IN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS;
    PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS; HGP_IMQ_OPS; CX_INJ]);;

let HYF_PP_CLASS = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> ideal_class (ring_of_integers(imq_field N)) (heegner_pp N 1) IN
           group_carrier(class_group(ring_of_integers(imq_field N)))`,
  ASM_SMT_TAC[HYF_PRIME_TWO_CLASS; HEEGNER_PP_PRIME_1]);;

let HYF_CNJ_CLASS = prove
 (`!N c k. squarefree N /\ (N == 7) (mod 8) /\
           c IN group_carrier(class_group(ring_of_integers(imq_field N)))
           ==> group_mul (class_group(ring_of_integers(imq_field N)))
                 (group_pow (class_group(ring_of_integers(imq_field N)))
                   (ideal_class (ring_of_integers(imq_field N))
                                (heegner_pp N 1)) k)
                 (group_inv (class_group(ring_of_integers(imq_field N))) c)
               IN group_carrier(class_group(ring_of_integers(imq_field N)))`,
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; HYF_PP_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The value of the families at any point of the class: two points of        *)
(* (k,c) differ by an element of Gamma_0(2^k), under which the maps are      *)
(* invariant.                                                                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_Y0_TAU = prove
 (`!N c z. squarefree N /\ (N == 7) (mod 8) /\
           c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
           heegner_tau N 1 6 c z
           ==> heegner_y0 N c = x064_psi z`,
  ASM_SMT_TAC[heegner_y0; HEEGNER_TAU_UNIQUE_1; X064_PSI_INVARIANT;
    HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

let HEEGNER_X0_TAU = prove
 (`!N c z. squarefree N /\ (N == 7) (mod 8) /\
           c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
           heegner_tau N 1 5 c z
           ==> heegner_x0 N c = x032_point z`,
  ASM_SMT_TAC[heegner_x0; HEEGNER_TAU_UNIQUE_1; X032_POINT_INVARIANT;
    HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* A point z of level 64 of the class c is a point of level 32 of c, and     *)
(* 2 z is a point of level 32 of c [pp]^-1.                                  *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_X0_TAU_64 = prove
 (`!N c z. squarefree N /\ (N == 7) (mod 8) /\
           c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
           heegner_tau N 1 6 c z
           ==> heegner_x0 N c = x032_point z /\
               heegner_x0 N
                 (group_mul (class_group(ring_of_integers(imq_field N))) c
                   (group_inv (class_group(ring_of_integers(imq_field N)))
                     (ideal_class (ring_of_integers(imq_field N))
                                  (heegner_pp N 1)))) =
               x032_point(Cx(&2) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `5`; `c:(complex->bool)->bool`; `z:complex`]
    HEEGNER_TAU_LOWER_1) THEN
  ASM_SMT_TAC[HEEGNER_X0_TAU; GROUP_MUL; GROUP_INV; HYF_PP_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The points lie on the curves, and the 2-isogeny E -> A maps the point of  *)
(* level 64 of c to the sum of the points of level 32 of c and c [pp]^-1.    *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_Y0_CURVE = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> ec_curve (tyz_curve complex_ring) (heegner_y0 N c) /\
             ec_curve curve_a32 (heegner_x0 N c)`,
  ASM_SMT_TAC[HEEGNER_TAU_EXISTS_1; HEEGNER_Y0_TAU; HEEGNER_X0_TAU_64;
    X064_PSI_CURVE; HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

let HEEGNER_Y0_ISOGENY = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> ec_isog2 complex_ring (Cx(&0),--Cx(&1)) (heegner_y0 N c) =
             ec_add curve_a32 (heegner_x0 N c)
               (heegner_x0 N
                 (group_mul (class_group(ring_of_integers(imq_field N))) c
                   (group_inv (class_group(ring_of_integers(imq_field N)))
                     (ideal_class (ring_of_integers(imq_field N))
                                  (heegner_pp N 1)))))`,
  ASM_SMT_TAC[HEEGNER_TAU_EXISTS_1; HEEGNER_Y0_TAU; HEEGNER_X0_TAU_64;
    X064_PSI_ISOGENY; HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation. The map z |-> -cnj z of the upper half-plane and     *)
(* the Fricke involution w |-> -1/(m w): their composite is                  *)
(* z |-> 1/(m cnj z).                                                        *)
(* ------------------------------------------------------------------------- *)

let HYF_UPPER_NEG_CNJ = prove
 (`!z. z IN upper_halfplane ==> --cnj z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let HYF_FRICKE_NEG_CNJ = prove
 (`!m z. --inv(Cx(&m) * --cnj z) = inv(Cx(&m) * cnj z)`,
  REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_INV_NEG; COMPLEX_NEG_NEG]);;

let HYF_FRICKE_INVOLUTION = prove
 (`!m z. ~(m = 0) ==> --inv(Cx(&m) * --inv(Cx(&m) * z)) = z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RNEG; COMPLEX_INV_NEG; COMPLEX_NEG_NEG;
    COMPLEX_INV_MUL; COMPLEX_INV_INV; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV;
    CX_INJ; REAL_OF_NUM_EQ; COMPLEX_MUL_LID]);;

let HEEGNER_Y0_CNJ = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> ec_map cnj (heegner_y0 N c) =
             ec_add (tyz_curve complex_ring)
               (ec_neg (tyz_curve complex_ring)
                 (heegner_y0 N
                   (group_mul (class_group(ring_of_integers(imq_field N)))
                     (group_pow (class_group(ring_of_integers(imq_field N)))
                       (ideal_class (ring_of_integers(imq_field N))
                                    (heegner_pp N 1)) 6)
                     (group_inv (class_group(ring_of_integers(imq_field N)))
                                c))))
               (SOME(Cx(&1),Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `6`; `c:(complex->bool)->bool`]
    HEEGNER_TAU_EXISTS_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HEEGNER_TAU_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `6`; `c:(complex->bool)->bool`; `z:complex`]
    HEEGNER_TAU_CNJ_1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`N:num`;
    `group_mul (class_group(ring_of_integers(imq_field N)))
       (group_pow (class_group(ring_of_integers(imq_field N)))
         (ideal_class (ring_of_integers(imq_field N)) (heegner_pp N 1)) 6)
       (group_inv (class_group(ring_of_integers(imq_field N))) c)`;
    `inv(Cx(&64) * cnj z)`] HEEGNER_Y0_TAU) THEN
  ASM_SIMP_TAC[HYF_CNJ_CLASS] THEN ASM_SMT_TAC[HEEGNER_Y0_TAU; X064_PSI_CNJ;
    X064_PSI_FRICKE_SYM; HYF_UPPER_NEG_CNJ; HYF_FRICKE_NEG_CNJ]);;

let HEEGNER_X0_CNJ = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> ec_map cnj (heegner_x0 N c) =
             ec_add curve_a32
               (ec_neg curve_a32
                 (heegner_x0 N
                   (group_mul (class_group(ring_of_integers(imq_field N)))
                     (group_pow (class_group(ring_of_integers(imq_field N)))
                       (ideal_class (ring_of_integers(imq_field N))
                                    (heegner_pp N 1)) 5)
                     (group_inv (class_group(ring_of_integers(imq_field N)))
                                c))))
               (SOME(Cx(&2),Cx(&4)))`,
  ASM_SMT_TAC[HEEGNER_TAU_EXISTS_1; HEEGNER_TAU_IN_UPPER_HALFPLANE;
    HEEGNER_TAU_CNJ_1; HEEGNER_X0_TAU; HYF_CNJ_CLASS; X032_POINT_CNJ;
    X032_POINT_FRICKE; HYF_FRICKE_INVOLUTION; HYF_FRICKE_NEG_CNJ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The point (1,0) of E has order 2.                                         *)
(* ------------------------------------------------------------------------- *)

let TYZ_CURVE_ORDER_2_POINT = prove
 (`SOME(Cx(&1),Cx(&0)) IN group_carrier(ec_group(tyz_curve complex_ring)) /\
   group_element_order (ec_group(tyz_curve complex_ring))
                       (SOME(Cx(&1),Cx(&0))) = 2`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IMQ_TYZ_GROUP; IN; IMQ_TYZ_CURVE_COMPLEX] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[GROUP_ELEMENT_ORDER_EQ_2; IMQ_TYZ_GROUP;
      TYZ_CURVE_TWO_TORSION]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the squares of a finite abelian group C. Let g : G -> H be a    *)
(* homomorphism of abelian groups, p an element of C, and y : C -> G,        *)
(* x : C -> H families with g(y a) = x a + x (a p^-1). Then g maps the       *)
(* difference of the sum of the y u and the sum of the y (p u), u running    *)
(* over the squares of C, to the neutral element.                            *)
(* ------------------------------------------------------------------------- *)

let HYF_ABELIAN_SHIFT = prove
 (`!(C:A group) p u.
        abelian_group C /\ p IN group_carrier C /\ u IN group_carrier C
        ==> group_mul C (group_mul C u (group_pow C p 2)) (group_inv C p) =
            group_mul C p u /\
            group_mul C (group_mul C p u) (group_inv C p) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul C p u:A = group_mul C u p` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN CONJ_TAC THEN GROUP_TAC);;

let HYF_SQUARES_KERNEL = prove
 (`!(G:A group) (H:B group) (C:K group) (g:A->B) (y:K->A) (x:K->B) p.
        abelian_group G /\ abelian_group H /\ abelian_group C /\
        FINITE(group_carrier C) /\
        group_homomorphism (G,H) g /\ p IN group_carrier C /\
        (!a. a IN group_carrier C
             ==> y a IN group_carrier G /\ x a IN group_carrier H) /\
        (!a. a IN group_carrier C
             ==> g(y a) =
                 group_mul H (x a) (x(group_mul C a (group_inv C p))))
        ==> g(group_div G
                 (group_sum G {group_pow C c 2 | c | c IN group_carrier C} y)
                 (group_sum G {group_pow C c 2 | c | c IN group_carrier C}
                            (\u. y(group_mul C p u)))) =
            group_id H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow C (p:K) 2 IN {group_pow C c 2 | c | c IN group_carrier C}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `p:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HGP_SQUARES_SUBGROUP) THEN
  SPEC_TAC(`{group_pow C c 2 | c | (c:K) IN group_carrier C}`,
           `h:K->bool`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!u:K. u IN h
          ==> u IN group_carrier C /\ group_mul C p u IN group_carrier C`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->B)(group_sum G h (y:K->A)) =
    group_mul H (group_sum H h (x:K->B))
                (group_sum H h (\v. x(group_mul C v (group_inv C p)))) /\
    g(group_sum G h (\u. y(group_mul C p u))) =
    group_mul H (group_sum H h (\v. x(group_mul C v (group_inv C p))))
                (group_sum H h x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HYF_SUM_HOMOMORPHISM_MUL THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; FINITE_SUBSET];
      MP_TAC(ISPECL
       [`H:B group`; `C:K group`; `h:K->bool`;
        `\v:K. (x:K->B)(group_mul C v (group_inv C p))`;
        `group_pow C (p:K) 2`] HGP_SUM_SUBGROUP_TRANSLATE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC HYF_SUM_HOMOMORPHISM_MUL THEN
      ASM_SIMP_TAC[HYF_ABELIAN_SHIFT; FINITE_SUBSET]];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; GROUP_SUM; abelian_group; GROUP_DIV_REFL;
    GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The clause heegner_two for a family y on E whose image under the          *)
(* 2-isogeny E -> A is x a + x (a [P]^-1) for a family x on A and a prime P  *)
(* above 2: the difference of the two sums over the squares lies in the      *)
(* kernel {O, (0,0)} of the isogeny.                                         *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWO_OF_ISOGENY = prove
 (`!y x N P.
      squarefree N /\
      prime_ideal (ring_of_integers(imq_field N)) P /\ Cx(&2) IN P /\
      (!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
           ==> ec_curve (tyz_curve complex_ring) (y N a) /\
               ec_curve curve_a32 (x a)) /\
      (!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
           ==> ec_isog2 complex_ring (Cx(&0),--Cx(&1)) (y N a) =
               ec_add curve_a32 (x a)
                 (x (group_mul (class_group(ring_of_integers(imq_field N))) a
                      (group_inv (class_group(ring_of_integers(imq_field N)))
                        (ideal_class (ring_of_integers(imq_field N)) P)))))
      ==> heegner_two y N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[heegner_two; heegner_genus_point] THEN
  EXISTS_TAC `P:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HYF_CLASS_GROUP) THEN
  MP_TAC(ISPECL
   [`ec_group(tyz_curve complex_ring)`; `ec_group curve_a32`;
    `class_group(ring_of_integers(imq_field N))`;
    `ec_isog2 complex_ring (Cx(&0),--Cx(&1))`;
    `(y:num->((complex->bool)->bool)->(complex#complex)option) N`;
    `x:((complex->bool)->bool)->(complex#complex)option`;
    `ideal_class (ring_of_integers(imq_field N)) (P:complex->bool)`]
   HYF_SQUARES_KERNEL) THEN
  ASM_SMT_TAC[HYF_PRIME_TWO_CLASS; IMQ_TYZ_GROUP; CURVE_A32_GROUP;
    CURVE_A32_ISOGENY; MODPARAM_A32_OPERATIONS; IN; GROUP_DIV; GROUP_SUM;
    GROUP_POW_EQ_ID; TYZ_CURVE_TWO_TORSION; DIVIDES_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The clauses (conj) and (two) of heegner_points for the family of level    *)
(* 64: with the point t = (1,0) and the class s = [pp]^3, and with the       *)
(* prime pp above 2.                                                         *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_Y0_CONJ = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> heegner_conj (SOME(Cx(&1),Cx(&0))) heegner_y0 N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heegner_conj] THEN
  EXISTS_TAC
   `group_pow (class_group(ring_of_integers(imq_field N)))
              (ideal_class (ring_of_integers(imq_field N))
                           (heegner_pp N 1)) 3` THEN
  ASM_SMT_TAC[GROUP_POW; GROUP_POW_POW; HYF_PP_CLASS; HEEGNER_Y0_CNJ]);;

let HEEGNER_Y0_TWO = prove
 (`!N. squarefree N /\ (N == 7) (mod 8) ==> heegner_two heegner_y0 N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HEEGNER_TWO_OF_ISOGENY THEN
  MAP_EVERY EXISTS_TAC [`heegner_x0 N`; `heegner_pp N 1`] THEN
  ASM_SIMP_TAC[HEEGNER_PP_PRIME_1; HEEGNER_Y0_CURVE; HEEGNER_Y0_ISOGENY]);;
