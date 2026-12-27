(* ========================================================================= *)
(* Hilbert's tenth problem over Q: a calculus of Diophantine conditions      *)
(* over Q on elements of the field L = Q(sqrt 2, i).                         *)
(*                                                                           *)
(* A subset of Q^V, for any index type V, is written                         *)
(*   {a | (!v. rational(a v)) /\ FM a}                                       *)
(* and is shown to be Diophantine over Q from the shape of the formula FM.   *)
(* An element of L is four rationals (H10/lfield.ml), so a condition on      *)
(* elements of L is a condition on tuples of rationals; the lemmas below     *)
(* are arranged so that the coordinates need not be written.                 *)
(*                                                                           *)
(* - Formulas: replacement by an equivalent formula, conjunction,            *)
(*   disjunction, conjunction over a list, change of the index type          *)
(*   (HDC_CONG, HDC_AND, HDC_OR, HDC_ALL, HDC_REINDEX).                      *)
(* - Terms: polynomial maps from Q^V to Q (ring_polyfun rational_field), to  *)
(*   L (sqrt2i_polyfun: the four coordinates are polynomial functions) and   *)
(*   to L^3 (sqrt2i_codefun; a triple is used for a point of an elliptic     *)
(*   curve over L with a flag). They are closed under the ring operations    *)
(*   of L and under the automorphism sigma, and the norm of a polynomial     *)
(*   map into L is a polynomial function (SQRT2I_POLYFUN_ADD, ..,            *)
(*   SQRT2I_POLYFUN_NORM). Equations between polynomial maps are             *)
(*   Diophantine (HDC_EQ, SQRT2I_POLYFUN_EQ, SQRT2I_CODEFUN_EQ).             *)
(* - Quantifiers: over a rational, over an element of L, over a triple of    *)
(*   elements of L (HDC_EXISTS_RATIONAL, HDC_EXISTS_SQRT2I,                  *)
(*   HDC_EXISTS_CODE). The bound object becomes the coordinates z(INR j) of  *)
(*   a tuple z on V + num.                                                   *)
(* - Functions from Q^V to L with a Diophantine graph (sqrt2i_diofun). They  *)
(*   contain the polynomial maps and are closed under all field operations   *)
(*   of L, inversion and division included (SQRT2I_DIOFUN_INV,               *)
(*   SQRT2I_DIOFUN_DIV), because in a field w = 1/x, with 1/0 = 0, if and    *)
(*   only if x^2 w = x and w^2 x = w (FIELD_INV_EQ_REGULAR). Equations       *)
(*   f = g and conditions f <> 0 between such functions are Diophantine      *)
(*   (SQRT2I_DIOFUN_EQ, SQRT2I_DIOFUN_NONZERO).                              *)
(* - Tactics for the side conditions and for taking a formula apart:         *)
(*   HDC_POLY_TAC, HDC_DIOFUN_TAC, HDC_TAC.                                  *)
(*                                                                           *)
(* The closure properties are the standard ones of Diophantine sets over a   *)
(* field; see B. Poonen, "Hilbert's tenth problem over rings of              *)
(* number-theoretic interest" (notes, Arizona Winter School 2003), and for   *)
(* the passage to coordinates over a subfield J. Denef, "Hilbert's tenth     *)
(* problem for quadratic rings" (Proc. Amer. Math. Soc. 48, 1975).           *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 63 theorems of this file are kept.  *)

needs "Elliptic/diomodel.ml";;
needs "H10/lfield.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Polynomial maps into L and into L^3; functions into L whose graph is      *)
(* Diophantine. The graph is a set of tuples on V + num, with the value in   *)
(* the coordinates INR 0, .., INR 3.                                         *)
(* ------------------------------------------------------------------------- *)

let sqrt2i_polyfun = new_definition
 `sqrt2i_polyfun (f:(V->real)->(real#real)#(real#real)) <=>
        ring_polyfun rational_field (\a. FST(FST(f a))) /\
        ring_polyfun rational_field (\a. SND(FST(f a))) /\
        ring_polyfun rational_field (\a. FST(SND(f a))) /\
        ring_polyfun rational_field (\a. SND(SND(f a)))`;;

let sqrt2i_codefun = new_definition
 `sqrt2i_codefun
    (c:(V->real)->
       ((real#real)#(real#real))#((real#real)#(real#real))#
       ((real#real)#(real#real))) <=>
        sqrt2i_polyfun (\a. FST(c a)) /\
        sqrt2i_polyfun (\a. FST(SND(c a))) /\
        sqrt2i_polyfun (\a. SND(SND(c a)))`;;

let sqrt2i_diofun = new_definition
 `sqrt2i_diofun (f:(V->real)->(real#real)#(real#real)) <=>
        (!a. (!v. rational(a v)) ==> f a IN ring_carrier sqrt2i_field) /\
        diophantine rational_field
         {z:(V+num)->real |
            (!u. rational(z u)) /\
            f (\v. z(INL v)) = ((z(INR 0),z(INR 1)),(z(INR 2),z(INR 3)))}`;;

(* ------------------------------------------------------------------------- *)
(* The inverse in a field, with 1/0 = 0, by two polynomial equations.        *)
(* ------------------------------------------------------------------------- *)

let FIELD_INV_EQ_REGULAR = prove
 (`!(k:A ring) x w.
        field k /\ x IN ring_carrier k /\ w IN ring_carrier k
        ==> (w = ring_inv k x <=>
             ring_mul k (ring_mul k x x) w = x /\
             ring_mul k (ring_mul k w w) x = w)`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets over Q in the form {a | a in Q^V /\ FM a}: equivalent    *)
(* formulas, the connectives, equations of polynomial functions, and         *)
(* reindexing of the coordinates.                                            *)
(* ------------------------------------------------------------------------- *)

let HDC_RATIONAL_POLYFUN = prove
 (`(!c. rational c ==> ring_polyfun rational_field (\x:V->real. c)) /\
   (!v. ring_polyfun rational_field (\x:V->real. x v)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x + g x)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x - g x)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x * g x)) /\
   (!f. ring_polyfun rational_field f
        ==> ring_polyfun rational_field (\x:V->real. --(f x))) /\
   (!f n. ring_polyfun rational_field f
          ==> ring_polyfun rational_field (\x:V->real. f x pow n))`,
  MP_TAC(end_itlist CONJ (map (ISPEC `rational_field`)
   [RING_POLYFUN_CONST; RING_POLYFUN_VAR; RING_POLYFUN_ADD;
    RING_POLYFUN_SUB; RING_POLYFUN_MUL; RING_POLYFUN_NEG;
    RING_POLYFUN_POW])) THEN
  REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS]);;

let HDC_POLYFUN_RATIONAL = prove
 (`!(f:(V->real)->real) a.
        ring_polyfun rational_field f /\ (!v. rational(a v))
        ==> rational(f a)`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` RING_POLYFUN_IN_CARRIER)));;

let HDC_POLYFUN_REINDEX = prove
 (`!(f:(V->real)->real) (h:V->W).
        ring_polyfun rational_field f
        ==> ring_polyfun rational_field (\z:W->real. f (\v. z(h v)))`,
  ASM_SIMP_TAC[RING_POLYFUN_COMPOSE; RING_POLYFUN_VAR]);;

let HDC_CONG = prove
 (`!(P:(V->real)->bool) Q.
        diophantine rational_field {a | (!v. rational(a v)) /\ P a} /\
        (!a. (!v. rational(a v)) ==> (P a <=> Q a))
        ==> diophantine rational_field {a | (!v. rational(a v)) /\ Q a}`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` SDM_CONG)));;

let HDC_AND = prove
 (`!(P:(V->real)->bool) Q.
        diophantine rational_field {a | (!v. rational(a v)) /\ P a} /\
        diophantine rational_field {a | (!v. rational(a v)) /\ Q a}
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ P a /\ Q a}`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` SDM_AND)));;

let HDC_OR = prove
 (`!(P:(V->real)->bool) Q.
        diophantine rational_field {a | (!v. rational(a v)) /\ P a} /\
        diophantine rational_field {a | (!v. rational(a v)) /\ Q a}
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ (P a \/ Q a)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{a:V->real | (!v. rational(a v)) /\ (P a \/ Q a)} =
    {a | (!v. rational(a v)) /\ P a} UNION
    {a | (!v. rational(a v)) /\ Q a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC DIOPHANTINE_UNION THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_RATIONAL_FIELD]]);;

let HDC_EQ = prove
 (`!(f:(V->real)->real) g.
        ring_polyfun rational_field f /\ ring_polyfun rational_field g
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ f a = g a}`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` PFORM_DIOPHANTINE_EQ)));;

let HDC_UNIV = prove
 (`diophantine rational_field {a:V->real | !v. rational(a v)}`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` DIOPHANTINE_UNIV)));;

let HDC_TRIVIAL = prove
 (`!P. (!a:V->real. (!v. rational(a v)) ==> P a)
       ==> diophantine rational_field {a | (!v. rational(a v)) /\ P a}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC `\a:V->real. T` THEN ASM_SIMP_TAC[HDC_UNIV]);;

let HDC_ALL = prove
 (`!(P:B->(V->real)->bool) l.
        (!b. MEM b l
             ==> diophantine rational_field
                  {a | (!v. rational(a v)) /\ P b a})
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ ALL (\b. P b a) l}`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; MEM; HDC_UNIV;
    HDC_AND]);;

let HDC_REINDEX = prove
 (`!(t:(W->real)->bool) (h:W->V).
        diophantine rational_field t
        ==> diophantine rational_field
             {z:V->real | (!v. rational(z v)) /\ (\w. z(h w)) IN t}`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]
   (ISPEC `rational_field` DIOPHANTINE_REINDEX)));;

(* ------------------------------------------------------------------------- *)
(* Polynomial maps into L: the coordinates of the operations of L, of sigma  *)
(* and of the norm are polynomials in the coordinates of the arguments.      *)
(* ------------------------------------------------------------------------- *)

let HDC_SQRT2I_COORDS = prove
 (`(!x. x IN ring_carrier sqrt2i_field <=>
        rational(FST(FST x)) /\ rational(SND(FST x)) /\
        rational(FST(SND x)) /\ rational(SND(SND x))) /\
   (!x. ring_neg sqrt2i_field x =
        ((--FST(FST x),--SND(FST x)),(--FST(SND x),--SND(SND x)))) /\
   (!x y. ring_add sqrt2i_field x y =
          ((FST(FST x) + FST(FST y),SND(FST x) + SND(FST y)),
           (FST(SND x) + FST(SND y),SND(SND x) + SND(SND y)))) /\
   (!x y. ring_sub sqrt2i_field x y =
          ((FST(FST x) - FST(FST y),SND(FST x) - SND(FST y)),
           (FST(SND x) - FST(SND y),SND(SND x) - SND(SND y)))) /\
   (!x y. ring_mul sqrt2i_field x y =
          ((FST(FST x) * FST(FST y) + &2 * SND(FST x) * SND(FST y) -
            FST(SND x) * FST(SND y) - &2 * SND(SND x) * SND(SND y),
            FST(FST x) * SND(FST y) + FST(FST y) * SND(FST x) -
            FST(SND x) * SND(SND y) - FST(SND y) * SND(SND x)),
           (FST(FST x) * FST(SND y) + FST(FST y) * FST(SND x) +
            &2 * SND(FST x) * SND(SND y) + &2 * SND(FST y) * SND(SND x),
            FST(FST x) * SND(SND y) + FST(FST y) * SND(SND x) +
            SND(FST x) * FST(SND y) + SND(FST y) * FST(SND x)))) /\
   (!x. sqrt2i_sigma x =
        ((FST(FST x),--SND(FST x)),(FST(SND x),--SND(SND x)))) /\
   (!x. sqrt2i_norm x =
        (FST(FST x) pow 2 + &2 * SND(FST x) pow 2 +
         FST(SND x) pow 2 + &2 * SND(SND x) pow 2) pow 2 -
        &8 * (FST(FST x) * SND(FST x) + FST(SND x) * SND(SND x)) pow 2)`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2I_FIELD_CLAUSES; SQRT2I_SIGMA;
    SQRT2I_NORM]);;

let HDC_RAT_POLY_TAC =
  let tac th =
    if is_imp(snd(strip_forall(concl th))) then MATCH_MP_TAC th
    else MATCH_ACCEPT_TAC th in
  let tacs = map tac (CONJUNCTS HDC_RATIONAL_POLYFUN) in
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE FIRST tacs) THEN
  RATIONAL_TAC;;

let SQRT2I_POLYFUN_TUPLE = prove
 (`!(f0:(V->real)->real) f1 f2 f3.
        sqrt2i_polyfun (\a. ((f0 a,f1 a),(f2 a,f3 a))) <=>
        ring_polyfun rational_field f0 /\ ring_polyfun rational_field f1 /\
        ring_polyfun rational_field f2 /\ ring_polyfun rational_field f3`,
  REWRITE_TAC[sqrt2i_polyfun; ETA_AX]);;

let SQRT2I_POLYFUN_CONST = prove
 (`!w. w IN ring_carrier sqrt2i_field ==> sqrt2i_polyfun (\a:V->real. w)`,
  ASM_SIMP_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS; HDC_RATIONAL_POLYFUN]);;

let SQRT2I_POLYFUN_ADD = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_polyfun f /\ sqrt2i_polyfun g
        ==> sqrt2i_polyfun (\a. ring_add sqrt2i_field (f a) (g a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_SUB = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_polyfun f /\ sqrt2i_polyfun g
        ==> sqrt2i_polyfun (\a. ring_sub sqrt2i_field (f a) (g a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_MUL = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_polyfun f /\ sqrt2i_polyfun g
        ==> sqrt2i_polyfun (\a. ring_mul sqrt2i_field (f a) (g a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_NEG = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> sqrt2i_polyfun (\a. ring_neg sqrt2i_field (f a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_POW = prove
 (`!(f:(V->real)->(real#real)#(real#real)) n.
        sqrt2i_polyfun f
        ==> sqrt2i_polyfun (\a. ring_pow sqrt2i_field (f a) n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; SQRT2I_POLYFUN_CONST; RING_1;
    SQRT2I_POLYFUN_MUL]);;

let SQRT2I_POLYFUN_SIGMA = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f ==> sqrt2i_polyfun (\a. sqrt2i_sigma (f a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_REINDEX = prove
 (`!(f:(V->real)->(real#real)#(real#real)) (h:V->W).
        sqrt2i_polyfun f
        ==> sqrt2i_polyfun (\z:W->real. f (\v. z(h v)))`,
  ASM_SMT_TAC[sqrt2i_polyfun; HDC_POLYFUN_REINDEX]);;

let SQRT2I_POLYFUN_CARRIER = prove
 (`!(f:(V->real)->(real#real)#(real#real)) a.
        sqrt2i_polyfun f /\ (!v. rational(a v))
        ==> f a IN ring_carrier sqrt2i_field`,
  ASM_SMT_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS; HDC_POLYFUN_RATIONAL]);;

let SQRT2I_POLYFUN_NORM = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> ring_polyfun rational_field (\a. sqrt2i_norm (f a))`,
  REWRITE_TAC[sqrt2i_polyfun; HDC_SQRT2I_COORDS] THEN
  REPEAT STRIP_TAC THEN HDC_RAT_POLY_TAC);;

let SQRT2I_POLYFUN_EQ_LEMMA_1 = prove
 (`!p q:(real#real)#(real#real).
      p = q <=>
      FST(FST p) = FST(FST q) /\ SND(FST p) = SND(FST q) /\
      FST(SND p) = FST(SND q) /\ SND(SND p) = SND(SND q)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; CONJ_ASSOC]);;

let SQRT2I_POLYFUN_EQ = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_polyfun f /\ sqrt2i_polyfun g
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ f a = g a}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sqrt2i_polyfun; SQRT2I_POLYFUN_EQ_LEMMA_1]
    THEN STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC HDC_AND THEN CONJ_TAC) THEN
  MATCH_MP_TAC HDC_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial maps into L^3.                                                 *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_CODEFUN_TRIPLE = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g h.
        sqrt2i_codefun (\a. (f a,g a,h a)) <=>
        sqrt2i_polyfun f /\ sqrt2i_polyfun g /\ sqrt2i_polyfun h`,
  REWRITE_TAC[sqrt2i_codefun; ETA_AX]);;

let SQRT2I_CODEFUN_CONST = prove
 (`!c. c IN ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field CROSS
            ring_carrier sqrt2i_field
       ==> sqrt2i_codefun (\a:V->real. c)`,
  SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; sqrt2i_codefun; SQRT2I_POLYFUN_CONST]);;

let SQRT2I_CODEFUN_REINDEX = prove
 (`!c (h:V->W).
        sqrt2i_codefun c
        ==> sqrt2i_codefun (\z:W->real. c (\v. z(h v)))`,
  ASM_SMT_TAC[sqrt2i_codefun; SQRT2I_POLYFUN_REINDEX]);;

let SQRT2I_CODEFUN_CARRIER_LEMMA_1 = prove
 (`!(x:A#B#C) s t u.
      x IN s CROSS t CROSS u <=>
      FST x IN s /\ FST(SND x) IN t /\ SND(SND x) IN u`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]);;

let SQRT2I_CODEFUN_CARRIER = prove
 (`!c (a:V->real).
        sqrt2i_codefun c /\ (!v. rational(a v))
        ==> c a IN ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field`,
  ASM_SMT_TAC[sqrt2i_codefun; SQRT2I_CODEFUN_CARRIER_LEMMA_1;
    SQRT2I_POLYFUN_CARRIER]);;

let SQRT2I_CODEFUN_EQ_LEMMA_1 = prove
 (`!p q:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)).
      p = q <=>
      FST p = FST q /\ FST(SND p) = FST(SND q) /\
      SND(SND p) = SND(SND q)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let SQRT2I_CODEFUN_EQ = prove
 (`!c d.
        sqrt2i_codefun c /\ sqrt2i_codefun d
        ==> diophantine rational_field
             {a:V->real | (!v. rational(a v)) /\ c a = d a}`,
  ASM_SIMP_TAC[sqrt2i_codefun; SQRT2I_CODEFUN_EQ_LEMMA_1; HDC_AND;
    SQRT2I_POLYFUN_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A tactic for the side conditions. HDC_POLY_TAC ths proves a goal          *)
(* `ring_polyfun rational_field f`, `sqrt2i_polyfun f` or                    *)
(* `sqrt2i_codefun c`, where f and c are abstractions \a. e over the tuple,  *)
(* or fails. The term e is built from the coordinates a v and from terms     *)
(* without a (which must be rational, or in L, or in L^3: by the             *)
(* assumptions and the closure properties of the rationals and of a ring)    *)
(* by the operations of Q and of L, sigma, the norm, tupling and             *)
(* projections; a variable that an assumption says is such a map may be      *)
(* applied to a or to a reindexed tuple \v. a(h v). The theorems ths are     *)
(* further rules, tried before these.                                        *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_POLYFUN_COORDS = prove
 (`(!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> ring_polyfun rational_field (\a. FST(FST(f a)))) /\
   (!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> ring_polyfun rational_field (\a. SND(FST(f a)))) /\
   (!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> ring_polyfun rational_field (\a. FST(SND(f a)))) /\
   (!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f
        ==> ring_polyfun rational_field (\a. SND(SND(f a))))`,
  SIMP_TAC[sqrt2i_polyfun]);;

let SQRT2I_CODEFUN_COMPONENTS = prove
 (`(!c. sqrt2i_codefun c ==> sqrt2i_polyfun (\a:V->real. FST(c a))) /\
   (!c. sqrt2i_codefun c ==> sqrt2i_polyfun (\a:V->real. FST(SND(c a)))) /\
   (!c. sqrt2i_codefun c ==> sqrt2i_polyfun (\a:V->real. SND(SND(c a))))`,
  SIMP_TAC[sqrt2i_codefun]);;

(* MATCH_MP_TAC or MATCH_ACCEPT_TAC with a given theorem, after its type     *)
(* variables have been instantiated to the index type of the goal: this      *)
(* serves theorems with hypotheses too.                                      *)

let (HDC_MATCH_TAC:thm->tactic) =
  fun th ->
    let c = snd(strip_forall(concl th)) in
    let imp = is_imp c in
    let ty = type_of(rand(if imp then snd(dest_imp c) else c)) in
    fun (asl,w as gl) ->
      let th' =
        try INST_TYPE (type_match ty (type_of(rand w)) []) th
        with Failure _ -> th in
      (if imp then MATCH_MP_TAC th' else MATCH_ACCEPT_TAC th') gl;;

let HDC_POLY_TAC_CROSS3 = prove
 (`!(x:A) (y:B) (z:C) s t u.
      x IN s /\ y IN t /\ z IN u ==> (x,y,z) IN s CROSS t CROSS u`,
  SIMP_TAC[IN_CROSS]);;

let (HDC_POLY_TAC:thm list->tactic) =
  let tac th =
    if is_imp(snd(strip_forall(concl th))) then MATCH_MP_TAC th
    else MATCH_ACCEPT_TAC th in
  let rev_rule th = GEN_ALL(snd(EQ_IMP_RULE(SPEC_ALL th))) in
  let rat_const,rat_ops =
    match CONJUNCTS HDC_RATIONAL_POLYFUN with
      c::ops -> c,ops
    | [] -> failwith "HDC_POLY_TAC" in
  let rules =
    rat_ops @ CONJUNCTS SQRT2I_POLYFUN_COORDS @
    [SQRT2I_POLYFUN_NORM; HDC_POLYFUN_REINDEX; rat_const;
     rev_rule SQRT2I_POLYFUN_TUPLE;
     SQRT2I_POLYFUN_ADD; SQRT2I_POLYFUN_SUB; SQRT2I_POLYFUN_MUL;
     SQRT2I_POLYFUN_NEG; SQRT2I_POLYFUN_POW; SQRT2I_POLYFUN_SIGMA] @
    CONJUNCTS SQRT2I_CODEFUN_COMPONENTS @
    [SQRT2I_POLYFUN_REINDEX; SQRT2I_POLYFUN_CONST;
     rev_rule SQRT2I_CODEFUN_TRIPLE; SQRT2I_CODEFUN_REINDEX;
     SQRT2I_CODEFUN_CONST;
     RATIONAL_NUM; RATIONAL_ADD; RATIONAL_SUB; RATIONAL_MUL; RATIONAL_DIV;
     RATIONAL_POW; RATIONAL_NEG; RATIONAL_INV;
     rev_rule(CONJUNCT1 SQRT2I_FIELD_CLAUSES);
     el 3 (CONJUNCTS SQRT2I_SIGMA);
     RING_0; RING_1; RING_OF_NUM; RING_OF_INT; RING_NEG; RING_INV; RING_POW;
     RING_ADD; RING_SUB; RING_MUL; RING_DIV; HDC_POLY_TAC_CROSS3] in
  fun ths ->
    let tacs = map HDC_MATCH_TAC ths @ map tac rules in
    REPEAT(CONJ_TAC ORELSE CONV_TAC(RAND_CONV ETA_CONV) ORELSE
           FIRST_ASSUM ACCEPT_TAC ORELSE FIRST tacs) THEN
    NO_TAC;;

(* ------------------------------------------------------------------------- *)
(* The quantifiers: over a rational, over an element of L, over a triple of  *)
(* elements of L. The bound object becomes coordinates INR j of a tuple on   *)
(* V + num.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HDC_EXISTS_RATIONAL = prove
 (`!(Q:(V->real)->real->bool).
        diophantine rational_field
         {z:(V+num)->real | (!u. rational(z u)) /\
                            Q (\v. z(INL v)) (z(INR 0))}
        ==> diophantine rational_field
             {a:V->real | (!v. rational(a v)) /\ ?x. rational x /\ Q a x}`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real. ?b:num->real.
        (!j. rational(b j)) /\ (Q:(V->real)->real->bool) a (b 0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`;
      `\(a:V->real) (b:num->real). (Q:(V->real)->real->bool) a (b 0)`]
     SDM_EXISTS) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[];
    X_GEN_TAC `a:V->real` THEN DISCH_TAC THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `\j:num. (x:real)` THEN ASM_REWRITE_TAC[]]]);;

let HDC_EXISTS_SQRT2I = prove
 (`!(Q:(V->real)->(real#real)#(real#real)->bool).
        diophantine rational_field
         {z:(V+num)->real |
            (!u. rational(z u)) /\
            Q (\v. z(INL v)) ((z(INR 0),z(INR 1)),(z(INR 2),z(INR 3)))}
        ==> diophantine rational_field
             {a:V->real | (!v. rational(a v)) /\
                          ?w. w IN ring_carrier sqrt2i_field /\ Q a w}`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real. ?b:num->real.
        (!j. rational(b j)) /\
        (Q:(V->real)->(real#real)#(real#real)->bool) a
          ((b 0,b 1),(b 2,b 3))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`;
      `\(a:V->real) (b:num->real).
          (Q:(V->real)->(real#real)#(real#real)->bool) a
            ((b 0,b 1),(b 2,b 3))`]
     SDM_EXISTS) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[];
    X_GEN_TAC `a:V->real` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_PAIR_THM; CONJUNCT1 SQRT2I_FIELD_CLAUSES] THEN
    EQ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x0:real`; `x1:real`; `x2:real`; `x3:real`] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `\j:num. if j = 0 then (x0:real) else if j = 1 then x1
                else if j = 2 then x2 else x3` THEN
      ASM_SMT_TAC[]]]);;

let HDC_EXISTS_CODE = prove
 (`!Q. diophantine rational_field
         {z:(V+num)->real |
            (!u. rational(z u)) /\
            Q (\v. z(INL v))
              (((z(INR 0),z(INR 1)),(z(INR 2),z(INR 3))),
               ((z(INR 4),z(INR 5)),(z(INR 6),z(INR 7))),
               ((z(INR 8),z(INR 9)),(z(INR 10),z(INR 11))))}
       ==> diophantine rational_field
            {a:V->real |
               (!v. rational(a v)) /\
               ?c. c IN ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field /\ Q a c}`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real. ?b:num->real.
        (!j. rational(b j)) /\
        (Q:(V->real)->
           ((real#real)#(real#real))#((real#real)#(real#real))#
           ((real#real)#(real#real))->bool) a
          (((b 0,b 1),(b 2,b 3)),
           ((b 4,b 5),(b 6,b 7)),
           ((b 8,b 9),(b 10,b 11)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`;
      `\(a:V->real) (b:num->real).
          (Q:(V->real)->
             ((real#real)#(real#real))#((real#real)#(real#real))#
             ((real#real)#(real#real))->bool) a
            (((b 0,b 1),(b 2,b 3)),
             ((b 4,b 5),(b 6,b 7)),
             ((b 8,b 9),(b 10,b 11)))`]
     SDM_EXISTS) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[];
    X_GEN_TAC `a:V->real` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_PAIR_THM; IN_CROSS;
                CONJUNCT1 SQRT2I_FIELD_CLAUSES] THEN
    EQ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`x0:real`; `x1:real`; `x2:real`; `x3:real`; `x4:real`; `x5:real`;
        `x6:real`; `x7:real`; `x8:real`; `x9:real`; `x10:real`;
        `x11:real`] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `\j:num. if j = 0 then (x0:real) else if j = 1 then x1
                else if j = 2 then x2 else if j = 3 then x3
                else if j = 4 then x4 else if j = 5 then x5
                else if j = 6 then x6 else if j = 7 then x7
                else if j = 8 then x8 else if j = 9 then x9
                else if j = 10 then x10 else x11` THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN GEN_TAC THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[])]]);;

(* The reindexing of a Diophantine set along a given map of index types      *)
(* (HDC_REINDEX with both type variables instantiated at once).              *)

let HDC_REINDEX_RULE h th =
  MATCH_MP (ISPECL [rand(concl th); h] HDC_REINDEX) th;;

(* A set of pairs of triples, Diophantine as a set of tuples on num + num,   *)
(* read at two polynomial maps into L^3.                                     *)

let HDC_CODE_SUBST2 = prove
 (`!S. diophantine rational_field
        {b:(num+num)->real |
           (!u. rational(b u)) /\
           S (((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))),
              ((b(INL 4),b(INL 5)),(b(INL 6),b(INL 7))),
              ((b(INL 8),b(INL 9)),(b(INL 10),b(INL 11))))
             (((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3))),
              ((b(INR 4),b(INR 5)),(b(INR 6),b(INR 7))),
              ((b(INR 8),b(INR 9)),(b(INR 10),b(INR 11))))}
       ==> !c1 c2.
              sqrt2i_codefun c1 /\ sqrt2i_codefun c2
              ==> diophantine rational_field
                   {a:V->real | (!v. rational(a v)) /\ S (c1 a) (c2 a)}`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real.
        ?d1. d1 IN ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field /\
             ?d2. d2 IN ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field /\
                  d1 = c1 a /\ d2 = c2 a /\
                  (S:((real#real)#(real#real))#((real#real)#(real#real))#
                     ((real#real)#(real#real))->
                     ((real#real)#(real#real))#((real#real)#(real#real))#
                     ((real#real)#(real#real))->bool) d1 d2` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_EXISTS_CODE THEN
    MATCH_MP_TAC HDC_EXISTS_CODE THEN BETA_TAC THEN
    REPEAT(MATCH_MP_TAC HDC_AND THEN CONJ_TAC) THENL
     [MATCH_MP_TAC SQRT2I_CODEFUN_EQ THEN HDC_POLY_TAC[];
      MATCH_MP_TAC SQRT2I_CODEFUN_EQ THEN HDC_POLY_TAC[];
      FIRST_X_ASSUM(MP_TAC o HDC_REINDEX_RULE
       `dio_join (\j:num. INL(INR j):(V+num)+num)
                 (\j:num. INR j:(V+num)+num)`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[dio_join]];
    ASM_SMT_TAC[SQRT2I_CODEFUN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Functions into L with a Diophantine graph: polynomial maps are such; the  *)
(* equation with a polynomial map; reindexing.                               *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_DIOFUN_POLYFUN = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_polyfun f ==> sqrt2i_diofun f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sqrt2i_diofun] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SQRT2I_POLYFUN_CARRIER];
    MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]]);;

let SQRT2I_DIOFUN_GRAPH = prove
 (`!(f:(V->real)->(real#real)#(real#real)) w.
        sqrt2i_diofun f /\ sqrt2i_polyfun w
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ f a = w a}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sqrt2i_diofun] THEN STRIP_TAC THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real.
        ?x. x IN ring_carrier sqrt2i_field /\
            (f:(V->real)->(real#real)#(real#real)) a = x /\ x = w a` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_EXISTS_SQRT2I THEN
    MATCH_MP_TAC HDC_AND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[];
    ASM_SMT_TAC[]]);;

let SQRT2I_DIOFUN_REINDEX = prove
 (`!(f:(V->real)->(real#real)#(real#real)) (h:V->W).
        sqrt2i_diofun f
        ==> sqrt2i_diofun (\z:W->real. f (\v. z(h v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sqrt2i_diofun] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o HDC_REINDEX_RULE
     `dio_join (\v:V. INL((h:V->W) v):W+num) (\j:num. INR j:W+num)`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; dio_join] THEN
    GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Closure of the functions with a Diophantine graph: composition with a     *)
(* map of one or of two variables on L whose graph is Diophantine (as a set  *)
(* of tuples on num + num, on (num + num) + num).                            *)
(* ------------------------------------------------------------------------- *)

let HDC_DIOFUN_UNARY = prove
 (`!g. (!x. x IN ring_carrier sqrt2i_field
            ==> g x IN ring_carrier sqrt2i_field) /\
       diophantine rational_field
        {b:(num+num)->real |
           (!u. rational(b u)) /\
           g ((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))) =
           ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3)))}
       ==> !(f:(V->real)->(real#real)#(real#real)).
              sqrt2i_diofun f ==> sqrt2i_diofun (\a. g (f a))`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [sqrt2i_diofun]) THEN
  REWRITE_TAC[sqrt2i_diofun] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\z:(V+num)->real.
        ?x. x IN ring_carrier sqrt2i_field /\
            (f:(V->real)->(real#real)#(real#real)) (\v. z(INL v)) = x /\
            (g:(real#real)#(real#real)->(real#real)#(real#real)) x =
            ((z(INR 0),z(INR 1)),(z(INR 2),z(INR 3)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_EXISTS_SQRT2I THEN BETA_TAC THEN
    MATCH_MP_TAC HDC_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT2I_DIOFUN_GRAPH THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT2I_DIOFUN_REINDEX THEN ASM_REWRITE_TAC[];
        HDC_POLY_TAC[]];
      FIRST_X_ASSUM(MP_TAC o HDC_REINDEX_RULE
       `dio_join (\j:num. INR j:(V+num)+num)
                 (\j:num. INL(INR j):(V+num)+num)`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[dio_join]];
    ASM_SMT_TAC[]]);;

let HDC_DIOFUN_BINARY = prove
 (`!g. (!x y. x IN ring_carrier sqrt2i_field /\
              y IN ring_carrier sqrt2i_field
              ==> g x y IN ring_carrier sqrt2i_field) /\
       diophantine rational_field
        {b:((num+num)+num)->real |
           (!u. rational(b u)) /\
           g ((b(INL(INL 0)),b(INL(INL 1))),(b(INL(INL 2)),b(INL(INL 3))))
             ((b(INL(INR 0)),b(INL(INR 1))),(b(INL(INR 2)),b(INL(INR 3)))) =
           ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3)))}
       ==> !(f1:(V->real)->(real#real)#(real#real)) f2.
              sqrt2i_diofun f1 /\ sqrt2i_diofun f2
              ==> sqrt2i_diofun (\a. g (f1 a) (f2 a))`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a:V->real. (!v. rational(a v))
                 ==> f1 a IN ring_carrier sqrt2i_field) /\
    (!a:V->real. (!v. rational(a v))
                 ==> f2 a IN ring_carrier sqrt2i_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[sqrt2i_diofun]; ALL_TAC] THEN
  REWRITE_TAC[sqrt2i_diofun] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\z:(V+num)->real.
        ?x. x IN ring_carrier sqrt2i_field /\
            ?y. y IN ring_carrier sqrt2i_field /\
                (f1:(V->real)->(real#real)#(real#real)) (\v. z(INL v)) = x /\
                (f2:(V->real)->(real#real)#(real#real)) (\v. z(INL v)) = y /\
                (g:(real#real)#(real#real)->(real#real)#(real#real)->
                   (real#real)#(real#real)) x y =
                ((z(INR 0),z(INR 1)),(z(INR 2),z(INR 3)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_EXISTS_SQRT2I THEN BETA_TAC THEN
    MATCH_MP_TAC HDC_EXISTS_SQRT2I THEN BETA_TAC THEN
    REPEAT(MATCH_MP_TAC HDC_AND THEN CONJ_TAC) THENL
     [MATCH_MP_TAC SQRT2I_DIOFUN_GRAPH THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT2I_DIOFUN_REINDEX THEN ASM_REWRITE_TAC[];
        HDC_POLY_TAC[]];
      MATCH_MP_TAC SQRT2I_DIOFUN_GRAPH THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT2I_DIOFUN_REINDEX THEN ASM_REWRITE_TAC[];
        HDC_POLY_TAC[]];
      FIRST_X_ASSUM(MP_TAC o HDC_REINDEX_RULE
       `dio_join
         (dio_join (\j:num. INL(INR j):((V+num)+num)+num)
                   (\j:num. INR j:((V+num)+num)+num))
         (\j:num. INL(INL(INR j)):((V+num)+num)+num)`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[dio_join]];
    ASM_SMT_TAC[]]);;

let SQRT2I_DIOFUN_NEG = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_diofun f
        ==> sqrt2i_diofun (\a. ring_neg sqrt2i_field (f a))`,
  MATCH_MP_TAC HDC_DIOFUN_UNARY THEN SIMP_TAC[RING_NEG] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_INV = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_diofun f
        ==> sqrt2i_diofun (\a. ring_inv sqrt2i_field (f a))`,
  MATCH_MP_TAC HDC_DIOFUN_UNARY THEN SIMP_TAC[RING_INV] THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\b:(num+num)->real.
        ring_mul sqrt2i_field
         (ring_mul sqrt2i_field
           ((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3)))
           ((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))))
         ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3))) =
        ((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))) /\
        ring_mul sqrt2i_field
         (ring_mul sqrt2i_field
           ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3)))
           ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3))))
         ((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))) =
        ((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_AND THEN CONJ_TAC THEN
    MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[];
    X_GEN_TAC `b:(num+num)->real` THEN DISCH_TAC THEN
    ASM_SMT_TAC[FIELD_INV_EQ_REGULAR; SQRT2I_FIELD_NUMBER_FIELD;
      SQRT2I_FIELD_CLAUSES]]);;

let SQRT2I_DIOFUN_SIGMA = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_diofun f ==> sqrt2i_diofun (\a. sqrt2i_sigma (f a))`,
  MATCH_MP_TAC HDC_DIOFUN_UNARY THEN SIMP_TAC[SQRT2I_SIGMA] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_POW = prove
 (`!(f:(V->real)->(real#real)#(real#real)) n.
        sqrt2i_diofun f
        ==> sqrt2i_diofun (\a. ring_pow sqrt2i_field (f a) n)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC HDC_DIOFUN_UNARY THEN SIMP_TAC[RING_POW] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_ADD = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_diofun f /\ sqrt2i_diofun g
        ==> sqrt2i_diofun (\a. ring_add sqrt2i_field (f a) (g a))`,
  MATCH_MP_TAC HDC_DIOFUN_BINARY THEN SIMP_TAC[RING_ADD] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_SUB = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_diofun f /\ sqrt2i_diofun g
        ==> sqrt2i_diofun (\a. ring_sub sqrt2i_field (f a) (g a))`,
  MATCH_MP_TAC HDC_DIOFUN_BINARY THEN SIMP_TAC[RING_SUB] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_MUL = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_diofun f /\ sqrt2i_diofun g
        ==> sqrt2i_diofun (\a. ring_mul sqrt2i_field (f a) (g a))`,
  MATCH_MP_TAC HDC_DIOFUN_BINARY THEN SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC SQRT2I_POLYFUN_EQ THEN HDC_POLY_TAC[]);;

let SQRT2I_DIOFUN_DIV = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_diofun f /\ sqrt2i_diofun g
        ==> sqrt2i_diofun (\a. ring_div sqrt2i_field (f a) (g a))`,
  ASM_SIMP_TAC[ring_div; SQRT2I_DIOFUN_MUL; SQRT2I_DIOFUN_INV]);;

(* ------------------------------------------------------------------------- *)
(* Equations and non-vanishing of functions with a Diophantine graph.        *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_DIOFUN_EQ = prove
 (`!(f:(V->real)->(real#real)#(real#real)) g.
        sqrt2i_diofun f /\ sqrt2i_diofun g
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ f a = g a}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real.
        ?x. x IN ring_carrier sqrt2i_field /\
            (f:(V->real)->(real#real)#(real#real)) a = x /\ g a = x` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HDC_EXISTS_SQRT2I THEN
    MATCH_MP_TAC HDC_AND THEN CONJ_TAC THEN
    MATCH_MP_TAC SQRT2I_DIOFUN_GRAPH THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC SQRT2I_DIOFUN_REINDEX THEN ASM_SIMP_TAC[];
       HDC_POLY_TAC[]]);
    ASM_SMT_TAC[sqrt2i_diofun]]);;

let SQRT2I_DIOFUN_NONZERO_LEMMA_1 = prove
 (`!(k:A ring) x.
      field k /\ x IN ring_carrier k
      ==> (ring_mul k x (ring_inv k x) = ring_1 k <=> ~(x = ring_0 k))`,
  FIELD_TAC);;

let SQRT2I_DIOFUN_NONZERO = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_diofun f
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ ~(f a = ring_0 sqrt2i_field)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:V->real. (!v. rational(a v))
                ==> f a IN ring_carrier sqrt2i_field`
  ASSUME_TAC THENL [ASM_MESON_TAC[sqrt2i_diofun]; ALL_TAC] THEN
  MATCH_MP_TAC HDC_CONG THEN
  EXISTS_TAC
   `\a:V->real.
        ring_mul sqrt2i_field
         ((f:(V->real)->(real#real)#(real#real)) a)
         (ring_inv sqrt2i_field (f a)) = ring_1 sqrt2i_field` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT2I_DIOFUN_EQ THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT2I_DIOFUN_MUL; SQRT2I_DIOFUN_INV];
      MATCH_MP_TAC SQRT2I_DIOFUN_POLYFUN THEN HDC_POLY_TAC[]];
    ASM_SIMP_TAC[SQRT2I_DIOFUN_NONZERO_LEMMA_1; SQRT2I_FIELD_NUMBER_FIELD]]);;

(* Conditions that hold on all of Q^V.                                       *)

let HDC_POLYFUN_IN_RATIONAL = prove
 (`!(f:(V->real)->real).
        ring_polyfun rational_field f
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\ rational(f a)}`,
  ASM_SIMP_TAC[HDC_TRIVIAL; HDC_POLYFUN_RATIONAL]);;

let SQRT2I_DIOFUN_IN_CARRIER = prove
 (`!(f:(V->real)->(real#real)#(real#real)).
        sqrt2i_diofun f
        ==> diophantine rational_field
             {a | (!v. rational(a v)) /\
                  f a IN ring_carrier sqrt2i_field}`,
  ASM_SIMP_TAC[HDC_TRIVIAL; sqrt2i_diofun]);;

let SQRT2I_CODEFUN_IN_CARRIER = prove
 (`!c. sqrt2i_codefun c
       ==> diophantine rational_field
            {a:V->real |
               (!v. rational(a v)) /\
               c a IN ring_carrier sqrt2i_field CROSS
                      ring_carrier sqrt2i_field CROSS
                      ring_carrier sqrt2i_field}`,
  ASM_SIMP_TAC[HDC_TRIVIAL; SQRT2I_CODEFUN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(*                                                                           *)
(* HDC_DIOFUN_TAC ths proves `sqrt2i_diofun (\a. l)` for a term l built by   *)
(* the field operations of L and sigma from terms that HDC_POLY_TAC ths      *)
(* accepts and from functions assumed to have a Diophantine graph.           *)
(*                                                                           *)
(* HDC_TAC rels ths takes the formula FM of a goal                           *)
(*   diophantine rational_field {a | (!v. rational(a v)) /\ FM}              *)
(* apart: conjunctions, disjunctions, and the three quantifiers in the       *)
(* shapes of HDC_EXISTS_RATIONAL, HDC_EXISTS_SQRT2I, HDC_EXISTS_CODE (also   *)
(* several variables at once: ?x y. x IN .. /\ y IN .. /\ ..). An atom is    *)
(* solved by the first theorem of rels that applies (a theorem with          *)
(* such a set in its conclusion, its hypotheses being proved by the two      *)
(* tactics above; or a Diophantine set t, for an atom (\w. a(h w)) IN t),    *)
(* or as an equation between polynomial maps or functions with a             *)
(* Diophantine graph, or as a condition e <> 0. An atom that nothing solves  *)
(* is left as a subgoal.                                                     *)
(* ------------------------------------------------------------------------- *)

let (HDC_DIOFUN_TAC:thm list->tactic) =
  let optacs = map MATCH_MP_TAC
   [SQRT2I_DIOFUN_ADD; SQRT2I_DIOFUN_SUB; SQRT2I_DIOFUN_MUL;
    SQRT2I_DIOFUN_DIV; SQRT2I_DIOFUN_NEG; SQRT2I_DIOFUN_INV;
    SQRT2I_DIOFUN_POW; SQRT2I_DIOFUN_SIGMA] in
  fun ths ->
    let rec tac gl =
     (FIRST_ASSUM ACCEPT_TAC ORELSE
      (CONV_TAC(RAND_CONV ETA_CONV) THEN tac) ORELSE
      (FIRST optacs THEN REPEAT CONJ_TAC THEN tac) ORELSE
      (MATCH_MP_TAC SQRT2I_DIOFUN_REINDEX THEN tac) ORELSE
      (MATCH_MP_TAC SQRT2I_DIOFUN_POLYFUN THEN HDC_POLY_TAC ths)) gl in
    tac;;

let (HDC_TAC:thm list->thm list->tactic) =
  let body_conv c =
    RAND_CONV(RAND_CONV(ABS_CONV(BINDER_CONV(RATOR_CONV(RAND_CONV
     (RAND_CONV c)))))) in
  let rec pull tm =
    ((BINDER_CONV pull THENC REWR_CONV RIGHT_EXISTS_AND_THM) ORELSEC
     REWR_CONV RIGHT_EXISTS_AND_THM) tm in
  let exists_tac =
    FIRST(map (fun th -> MATCH_MP_TAC th THEN BETA_TAC)
     [HDC_EXISTS_RATIONAL; HDC_EXISTS_SQRT2I; HDC_EXISTS_CODE]) in
  fun rels ths ->
    let side =
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      (HDC_POLY_TAC ths ORELSE HDC_DIOFUN_TAC ths ORELSE
       FIRST_ASSUM ACCEPT_TAC) in
    let rel th =
      if is_imp(snd(strip_forall(concl th)))
      then HDC_MATCH_TAC th THEN side
      else HDC_MATCH_TAC th ORELSE
           (MATCH_MP_TAC HDC_REINDEX THEN HDC_MATCH_TAC th) in
    let atoms =
      map rel rels @
      map (fun th -> MATCH_MP_TAC th THEN side)
       [HDC_EQ; SQRT2I_POLYFUN_EQ; SQRT2I_CODEFUN_EQ; SQRT2I_DIOFUN_EQ;
        DIOPHANTINE_RATIONAL_POLYFUN_NONZERO; SQRT2I_DIOFUN_NONZERO;
        HDC_POLYFUN_IN_RATIONAL; SQRT2I_DIOFUN_IN_CARRIER;
        SQRT2I_CODEFUN_IN_CARRIER] in
    let rec tac gl =
     (FIRST atoms ORELSE
      (MATCH_MP_TAC HDC_AND THEN CONJ_TAC THEN tac) ORELSE
      (MATCH_MP_TAC HDC_OR THEN CONJ_TAC THEN tac) ORELSE
      (exists_tac THEN tac) ORELSE
      (CONV_TAC(body_conv(BINDER_CONV pull)) THEN exists_tac THEN tac) ORELSE
      ALL_TAC) gl in
    tac;;
