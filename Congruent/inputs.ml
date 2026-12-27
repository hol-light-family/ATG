(* ========================================================================= *)
(* The genus criterion for congruent numbers D = 7 (mod 8): the fields, the  *)
(* curve, the sums of a family of points, and the two properties of the      *)
(* Heegner family.                                                           *)
(*                                                                           *)
(* The criterion (TYZ7_GENUS_CRITERION of Congruent/comparison.ml; Y. Tian,  *)
(* X. Yuan and S. Zhang, "Genus periods, genus points and congruent number   *)
(* problem", Asian J. Math. 21 (2017)) is proved with the family heegner_y0  *)
(* of Congruent/heegnerfamily.ml. This file has the definitions in which the *)
(* proof is written; the two properties are stated for an arbitrary family   *)
(* y, and Congruent/criterion.ml derives from them, for every such family,   *)
(* that the trace has infinite order when the genus sum is odd               *)
(* (HEEGNER_TRACE_INFINITE_ORDER).                                           *)
(*                                                                           *)
(* The setting is the field of complex numbers. imq_field d is its subfield  *)
(* Q(sqrt(-d)), and tyz_curve k is the curve E: y^2 = x^3 - x over a         *)
(* subfield k; points are elements of ec_group(tyz_curve complex_ring). A    *)
(* family y gives a point y N a of E for a squarefree N = 7 (mod 8) and an   *)
(* ideal class a of Q(sqrt(-N)). Its sums:                                   *)
(*                                                                           *)
(* - heegner_trace y N: the sum of the y N a over all classes a;             *)
(* - heegner_genus_point y N: the sum over the squares of the class group;   *)
(* - heegner_character_point y N d: the sum of the chi(a) y N a, chi the     *)
(*   genus character of d (genus_character of ANT/genus_characters.ml: the   *)
(*   Jacobi symbol modulo d of the norm of an ideal of the class).           *)
(*                                                                           *)
(* heegner_points y: there is a point t of order 2 of E such that for every  *)
(* squarefree N = 7 (mod 8):                                                 *)
(*                                                                           *)
(* - heegner_galois y N: the points y N a are rational over a finite Galois  *)
(*   extension l of Q(sqrt(-N)) inside the algebraic numbers, and there is   *)
(*   a finite set S of prime ideals of Q(sqrt(-N)) such that for a prime     *)
(*   ideal P outside S whose norm is a prime number, a prime ideal Q of l    *)
(*   above P and an automorphism f of l over Q(sqrt(-N)) with                *)
(*   f x = x^(norm P) (mod Q) for all integers x of l, f maps y N a to       *)
(*   y N (a [P]^-1). (The zero ideal is a prime ideal in the sense of        *)
(*   prime_ideal; S may contain it.)                                         *)
(* - heegner_conj t y N: complex conjugation maps y N a to                   *)
(*   t - y N (s^2 a^-1), for a class s that does not depend on a.            *)
(* - heegner_two y N: for some prime ideal P above 2, the sum of the y N u   *)
(*   and the sum of the y N ([P] u), u running over the squares of the       *)
(*   class group, differ by a point of finite order.                         *)
(*                                                                           *)
(* These are properties of the Heegner points of level 64 on E (B. Gross,    *)
(* "Heegner points on X_0(N)", in: Modular forms, Ellis Horwood 1984): the   *)
(* action of the Frobenius elements is the main theorem of complex           *)
(* multiplication in the form of the congruence of Kronecker and Hasse.      *)
(*                                                                           *)
(* heegner_comparison y: for squarefree d0 d1 with d0 = 7 and d1 = 1 modulo  *)
(* 8 and d1 > 1 there are an odd M and an integer l of the parity of         *)
(* tyz1_genus_sum genus_class_number d1 (Congruent/genussums.ml) such that   *)
(*                                                                           *)
(*   M * heegner_character_point y (d0 d1) d1                                *)
(*     - 2^omega(d1) * l * heegner_trace y d0                                *)
(*                                                                           *)
(* is a point of finite order, omega(d1) being the number of primes of d1.   *)
(* In the literature this follows from the formula of Gross and Zagier, the  *)
(* theorem of Kolyvagin, and Theorem 1.1 of Tian, Yuan and Zhang on the      *)
(* values L(E_d,1) of the twists of E by d = 1 (mod 8).                      *)
(*                                                                           *)
(* Both properties are theorems for the family heegner_y0 of the Heegner     *)
(* points of level 64: HEEGNER_POINTS_Y0 (Congruent/heegnergalois.ml) and    *)
(* HEEGNER_COMPARISON_Y0 (Congruent/comparison.ml). The second is proved     *)
(* there without the three theorems just named (doc/ROUTE_H10.md, section    *)
(* 5).                                                                       *)
(* ========================================================================= *)

needs "ANT/algebraic_numbers.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/genus_characters.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "Congruent/genussums.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The fields and the curve.                                                 *)
(* ------------------------------------------------------------------------- *)

let imq_field = new_definition
 `imq_field (d:num) =
        subfield_generated complex_ring {ii * Cx(sqrt(&d))}`;;

let tyz_curve = new_definition
 `tyz_curve (k:complex ring) =
        (k,Cx(&0),Cx(&0),Cx(&0),--Cx(&1),Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* The three sums of a family of points.                                     *)
(* ------------------------------------------------------------------------- *)

let heegner_trace = new_definition
 `heegner_trace
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num) =
        group_sum (ec_group(tyz_curve complex_ring))
          (group_carrier(class_group(ring_of_integers(imq_field N))))
          (y N)`;;

let heegner_genus_point = new_definition
 `heegner_genus_point
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num) =
        group_sum (ec_group(tyz_curve complex_ring))
          {group_pow (class_group(ring_of_integers(imq_field N))) c 2 | c |
           c IN group_carrier(class_group(ring_of_integers(imq_field N)))}
          (y N)`;;

let heegner_character_point = new_definition
 `heegner_character_point
     (y:num->((complex->bool)->bool)->(complex#complex)option)
     (N:num) (d:num) =
        group_sum (ec_group(tyz_curve complex_ring))
          (group_carrier(class_group(ring_of_integers(imq_field N))))
          (\a. group_zpow (ec_group(tyz_curve complex_ring)) (y N a)
                          (genus_character (imq_field N) d a))`;;

(* ------------------------------------------------------------------------- *)
(* The Heegner family.                                                       *)
(* ------------------------------------------------------------------------- *)

let heegner_frobenius = new_definition
 `heegner_frobenius
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num)
     (l:complex->bool) (S:(complex->bool)->bool) <=>
        l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
        FINITE S /\
        (!a. a IN group_carrier(class_group(ring_of_integers(imq_field N)))
             ==> ec_curve (tyz_curve(subfield_generated algebraic_numbers l))
                          (y N a)) /\
        (!P Q f a.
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
             a IN group_carrier(class_group(ring_of_integers(imq_field N)))
             ==> ec_map f (y N a) =
                 y N (group_mul
                       (class_group(ring_of_integers(imq_field N))) a
                       (group_inv
                         (class_group(ring_of_integers(imq_field N)))
                         (ideal_class (ring_of_integers(imq_field N)) P))))`;;

let heegner_galois = new_definition
 `heegner_galois
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num) <=>
        ?l S. heegner_frobenius y N l S`;;

let heegner_conj = new_definition
 `heegner_conj (t:(complex#complex)option)
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num) <=>
        ?s. s IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
            !a. a IN group_carrier
                      (class_group(ring_of_integers(imq_field N)))
                ==> ec_map cnj (y N a) =
                    ec_add (tyz_curve complex_ring)
                      (ec_neg (tyz_curve complex_ring)
                        (y N (group_mul
                               (class_group(ring_of_integers(imq_field N)))
                               (group_pow
                                 (class_group(ring_of_integers(imq_field N)))
                                 s 2)
                               (group_inv
                                 (class_group(ring_of_integers(imq_field N)))
                                 a))))
                      t`;;

let heegner_two = new_definition
 `heegner_two
     (y:num->((complex->bool)->bool)->(complex#complex)option) (N:num) <=>
        ?P. prime_ideal (ring_of_integers(imq_field N)) P /\
            Cx(&2) IN P /\
            ~(group_element_order (ec_group(tyz_curve complex_ring))
               (group_div (ec_group(tyz_curve complex_ring))
                 (heegner_genus_point y N)
                 (group_sum (ec_group(tyz_curve complex_ring))
                   {group_pow (class_group(ring_of_integers(imq_field N)))
                              c 2 | c |
                    c IN group_carrier
                          (class_group(ring_of_integers(imq_field N)))}
                   (\u. y N (group_mul
                              (class_group(ring_of_integers(imq_field N)))
                              (ideal_class (ring_of_integers(imq_field N)) P)
                              u)))) = 0)`;;

let heegner_points = new_definition
 `heegner_points
     (y:num->((complex->bool)->bool)->(complex#complex)option) <=>
        ?t. t IN group_carrier(ec_group(tyz_curve complex_ring)) /\
            group_element_order (ec_group(tyz_curve complex_ring)) t = 2 /\
            !N. squarefree N /\ (N == 7) (mod 8)
                ==> heegner_galois y N /\ heegner_conj t y N /\
                    heegner_two y N`;;

(* ------------------------------------------------------------------------- *)
(* The comparison.                                                           *)
(* ------------------------------------------------------------------------- *)

let heegner_comparison = new_definition
 `heegner_comparison
     (y:num->((complex->bool)->bool)->(complex#complex)option) <=>
        !d0 d1. squarefree(d0 * d1) /\
                (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\ 1 < d1
                ==> ?M l. ODD M /\
                          (l == &(tyz1_genus_sum genus_class_number d1))
                          (mod &2) /\
                          ~(group_element_order
                              (ec_group(tyz_curve complex_ring))
                              (group_div (ec_group(tyz_curve complex_ring))
                                (group_pow (ec_group(tyz_curve complex_ring))
                                  (heegner_character_point y (d0 * d1) d1) M)
                                (group_zpow
                                  (ec_group(tyz_curve complex_ring))
                                  (heegner_trace y d0)
                                  (&(2 EXP CARD {p | prime p /\
                                                     p divides d1}) * l))) =
                            0)`;;
