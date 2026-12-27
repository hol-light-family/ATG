(* ------------------------------------------------------------------------- *)
(* Polygon webs: finite state spaces with a mix operation along every cut    *)
(* (slices of sites), local readouts and separable kernels; strands with     *)
(* labels on sorted edges between sites, webs of strands with their costs,   *)
(* the uncrossing potential; polygons (a state space, a web on the joint     *)
(* space of boundary inputs and states, a separable kernel), their values,   *)
(* size bounds, energy, and the thin decoder of a fat-noncrossing polygon    *)
(* (TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_THIN).                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_decoder.ml and   *)
(* Tensor/tr_tensor_diagonal_patch_cut.ml):                                  *)
(* - A space is a define_type record (A)tr_tensor_diagonal_patch_space       *)
(*   polymorphic in the element type, with the element carrier as a set      *)
(*   (tr_tensor_diagonal_patch_space_el X), the mix operation                *)
(*   (tr_tensor_diagonal_patch_space_mix X) and the validity predicate       *)
(*   tr_tensor_diagonal_patch_space X (carrier finite, mix closed on it,     *)
(*   mix S (mix S x y) (mix S y x) = x on it).                               *)
(*   tr_tensor_diagonal_patch_space_prod,                                    *)
(*   tr_tensor_diagonal_patch_space_atom (a finite set of any type) and      *)
(*   tr_tensor_diagonal_patch_space_family (a finite index set V with        *)
(*   positions and finite fibres; the elements are EXTENSIONAL functions)    *)
(*   are constructors with validity theorems                                 *)
(*   (TR_TENSOR_DIAGONAL_PATCH_SPACE_PROD, _SPACE_ATOM, _SPACE_FAMILY).      *)
(* - tr_tensor_diagonal_patch_preserves includes that p maps carrier into    *)
(*   carrier; tr_tensor_diagonal_patch_local,                                *)
(*   tr_tensor_diagonal_patch_separable_at,                                  *)
(*   tr_tensor_diagonal_patch_separable and every statement about elements   *)
(*   quantify over the carrier.                                              *)
(* - The sorted edges are the set tr_tensor_diagonal_patch_edge N of pairs   *)
(*   (src,tgt) with src <= tgt < N; src is FST, tgt is SND.                  *)
(*   TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE also states FINITE.                  *)
(* - The labels of width d are tr_tensor_diagonal_crossing_label d (numbers  *)
(*   below 2 pow d). A strand is a define_type record (d, a, b) with the     *)
(*   validity tr_tensor_diagonal_patch_strand X e (a and b take labels of    *)
(*   width d on the carrier, locality). tr_tensor_diagonal_patch_pack is the *)
(*   explicit bijection (x,y) to x + 2 pow a times y, see                    *)
(*   TR_TENSOR_DIAGONAL_PATCH_PACK.                                          *)
(* - A web is a function from pairs to strands with the validity             *)
(*   tr_tensor_diagonal_patch_web N X W (a strand of X on each edge);        *)
(*   tr_tensor_diagonal_patch_web_ok, tr_tensor_diagonal_patch_web_cost,     *)
(*   tr_tensor_diagonal_patch_web_fat, tr_tensor_diagonal_patch_web_Tag and  *)
(*   tr_tensor_diagonal_patch_web_tag take N, as they range over edges.      *)
(*   tr_tensor_diagonal_patch_web_Tag (capital T) is the set of the tags of  *)
(*   a cut, tr_tensor_diagonal_patch_web_tag the tag of an element. The      *)
(*   validity of tr_tensor_diagonal_patch_web_pull is                        *)
(*   TR_TENSOR_DIAGONAL_PATCH_WEB_PULL.                                      *)
(* - tr_tensor_diagonal_patch_potential takes N. A polygon is a define_type  *)
(*   record (A)tr_tensor_diagonal_patch_polygon of a space, a web and a      *)
(*   kernel (tr_tensor_diagonal_patch_polygon_omega,                         *)
(*   tr_tensor_diagonal_patch_polygon_web,                                   *)
(*   tr_tensor_diagonal_patch_polygon_g) with validity                       *)
(*   tr_tensor_diagonal_patch_polygon N w s P. Polygons are polymorphic in   *)
(*   the state type; TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM transports any  *)
(*   polygon to one with states in num (same values, smallness, strand       *)
(*   widths, energy), for statements quantifying over all polygons.          *)
(* - tr_tensor_diagonal_patch_polygon_eval,                                  *)
(*   tr_tensor_diagonal_patch_polygon_small and                              *)
(*   tr_tensor_diagonal_patch_polygon_energy take N (and                     *)
(*   tr_tensor_diagonal_patch_polygon_small also w, s); the sums are isum    *)
(*   over the carriers (the kernel and the readouts are integer valued).     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 91 of the 92 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_cut.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spaces with mixing.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_space_INDUCT,tr_tensor_diagonal_patch_space_RECURSION = define_type
 "tr_tensor_diagonal_patch_space =
    tr_tensor_diagonal_patch_mk_space (A->bool) ((num->bool)->A->A->A)";;

let tr_tensor_diagonal_patch_space_el = define
 `tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_mk_space (el:A->bool) mx) = el`;;

let tr_tensor_diagonal_patch_space_mix = define
 `tr_tensor_diagonal_patch_space_mix (tr_tensor_diagonal_patch_mk_space (el:A->bool) mx) = mx`;;

let tr_tensor_diagonal_patch_space = new_definition
 `tr_tensor_diagonal_patch_space (X:(A)tr_tensor_diagonal_patch_space) <=>
    FINITE (tr_tensor_diagonal_patch_space_el X) /\
    (!S x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X
             ==> tr_tensor_diagonal_patch_space_mix X S x y IN tr_tensor_diagonal_patch_space_el X) /\
    (!S x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X
             ==> tr_tensor_diagonal_patch_space_mix X S (tr_tensor_diagonal_patch_space_mix X S x y)
                   (tr_tensor_diagonal_patch_space_mix X S y x) = x)`;;

let tr_tensor_diagonal_patch_space_prod = new_definition
 `tr_tensor_diagonal_patch_space_prod (X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) =
    tr_tensor_diagonal_patch_mk_space
      (tr_tensor_diagonal_patch_space_el X CROSS tr_tensor_diagonal_patch_space_el Y)
      (\S x y. tr_tensor_diagonal_patch_space_mix X S (FST x) (FST y),
               tr_tensor_diagonal_patch_space_mix Y S (SND x) (SND y))`;;

let TR_TENSOR_DIAGONAL_PATCH_SPACE_PROD = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space).
     tr_tensor_diagonal_patch_space X /\ tr_tensor_diagonal_patch_space Y
     ==> tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_space_prod X Y)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_space; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix; FORALL_PAIR_THM;
    IN_CROSS; FINITE_CROSS]);;

let tr_tensor_diagonal_patch_space_atom = new_definition
 `tr_tensor_diagonal_patch_space_atom (al:A->bool) (i:num) =
    tr_tensor_diagonal_patch_mk_space al (\S x y. if S i then x else y)`;;

let TR_TENSOR_DIAGONAL_PATCH_SPACE_ATOM = prove
 (`!(al:A->bool) i. FINITE al ==> tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_space_atom al i)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_space; tr_tensor_diagonal_patch_space_atom;
              tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_diagonal_patch_space_family = new_definition
 `tr_tensor_diagonal_patch_space_family (V:V->bool) (pos:V->num) (al:V->A->bool) =
    tr_tensor_diagonal_patch_mk_space (cartesian_product V al)
      (\S x y. \v. if S (pos v) then x v else y v)`;;

let TR_TENSOR_DIAGONAL_PATCH_SPACE_FAMILY = prove
 (`!(V:V->bool) (pos:V->num) (al:V->A->bool).
     FINITE V /\ (!v. v IN V ==> FINITE (al v))
     ==> tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_space_family V pos al)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_space; tr_tensor_diagonal_patch_space_family;
              tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE];
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Preserved maps, local readouts, separable kernels.                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_preserves = new_definition
 `tr_tensor_diagonal_patch_preserves (X:(A)tr_tensor_diagonal_patch_space)
      (Y:(B)tr_tensor_diagonal_patch_space) (p:A->B) <=>
    (!x. x IN tr_tensor_diagonal_patch_space_el X ==> p x IN tr_tensor_diagonal_patch_space_el Y) /\
    (!S x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X
             ==> p (tr_tensor_diagonal_patch_space_mix X S x y) =
                 tr_tensor_diagonal_patch_space_mix Y S (p x) (p y))`;;

let tr_tensor_diagonal_patch_local = new_definition
 `tr_tensor_diagonal_patch_local (X:(A)tr_tensor_diagonal_patch_space) (i:num) (f:A->B) <=>
    !S x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X
            ==> f (tr_tensor_diagonal_patch_space_mix X S x y) = (if S i then f x else f y)`;;

let tr_tensor_diagonal_patch_separable_at = new_definition
 `tr_tensor_diagonal_patch_separable_at (X:(A)tr_tensor_diagonal_patch_space) (S:num->bool) (g:A->int) <=>
    !x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X
          ==> g (tr_tensor_diagonal_patch_space_mix X S x y) * g (tr_tensor_diagonal_patch_space_mix X S y x) =
              g x * g y`;;

let tr_tensor_diagonal_patch_separable = new_definition
 `tr_tensor_diagonal_patch_separable (X:(A)tr_tensor_diagonal_patch_space) (g:A->int) <=>
    !S. tr_tensor_diagonal_patch_separable_at X S g`;;

let TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) i (f:A->B) (p:B->C).
     tr_tensor_diagonal_patch_local X i f ==> tr_tensor_diagonal_patch_local X i (\x. p (f x))`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_local]);;

let TR_TENSOR_DIAGONAL_PATCH_LOCAL_PULL = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) i (f:B->C) p.
     tr_tensor_diagonal_patch_local Y i f /\ tr_tensor_diagonal_patch_preserves X Y p
     ==> tr_tensor_diagonal_patch_local X i (\x. f (p x))`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_preserves]);;

let TR_TENSOR_DIAGONAL_PATCH_LOCAL_PAIR = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) i (f:A->B) (g:A->C).
     tr_tensor_diagonal_patch_local X i f /\ tr_tensor_diagonal_patch_local X i g
     ==> tr_tensor_diagonal_patch_local X i (\x. f x,g x)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_local]);;

let TR_TENSOR_DIAGONAL_PATCH_LOCAL_SEPARABLE = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) i (g:A->int).
     tr_tensor_diagonal_patch_local X i g ==> tr_tensor_diagonal_patch_separable X g`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_separable;
    tr_tensor_diagonal_patch_separable_at]);;

let TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_MUL = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (g:A->int) t.
     tr_tensor_diagonal_patch_separable X g /\ tr_tensor_diagonal_patch_separable X t
     ==> tr_tensor_diagonal_patch_separable X (\x. g x * t x)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_separable; tr_tensor_diagonal_patch_separable_at] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`S:num->bool`; `x:A`; `y:A`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`S:num->bool`; `x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;

let TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_PULL = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) (g:B->int) p.
     tr_tensor_diagonal_patch_separable Y g /\ tr_tensor_diagonal_patch_preserves X Y p
     ==> tr_tensor_diagonal_patch_separable X (\x. g (p x))`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_separable; tr_tensor_diagonal_patch_separable_at;
    tr_tensor_diagonal_patch_preserves]);;

(* ------------------------------------------------------------------------- *)
(* Sorted edges and strands.                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_edge = new_definition
 `tr_tensor_diagonal_patch_edge N = {(a,b) | a,b | a <= b /\ b < N}`;;

let TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE = prove
 (`!N. FINITE (tr_tensor_diagonal_patch_edge N) /\ CARD (tr_tensor_diagonal_patch_edge N) <= N * N`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_edge N SUBSET {a:num | a < N} CROSS {b:num | b < N}`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_patch_edge; SUBSET; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_SUBSET; CARD_SUBSET; CARD_CROSS;
    CARD_NUMSEG_LT]);;

let tr_tensor_diagonal_patch_edge_cuts = new_definition
 `tr_tensor_diagonal_patch_edge_cuts (S:num->bool) (e:num#num) <=> ~(S (FST e) <=> S (SND e))`;;

let tr_tensor_diagonal_patch_strand_INDUCT,tr_tensor_diagonal_patch_strand_RECURSION = define_type
 "tr_tensor_diagonal_patch_strand =
    tr_tensor_diagonal_patch_mk_strand num (A->num) (A->num)";;

let tr_tensor_diagonal_patch_strand_d = define
 `tr_tensor_diagonal_patch_strand_d (tr_tensor_diagonal_patch_mk_strand d (a:A->num) b) = d`;;

let tr_tensor_diagonal_patch_strand_a = define
 `tr_tensor_diagonal_patch_strand_a (tr_tensor_diagonal_patch_mk_strand d (a:A->num) b) = a`;;

let tr_tensor_diagonal_patch_strand_b = define
 `tr_tensor_diagonal_patch_strand_b (tr_tensor_diagonal_patch_mk_strand d (a:A->num) b) = b`;;

let tr_tensor_diagonal_patch_strand = new_definition
 `tr_tensor_diagonal_patch_strand (X:(A)tr_tensor_diagonal_patch_space) (e:num#num)
      (t:(A)tr_tensor_diagonal_patch_strand) <=>
    (!x. x IN tr_tensor_diagonal_patch_space_el X
         ==> tr_tensor_diagonal_patch_strand_a t x IN
               tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_patch_strand_d t) /\
             tr_tensor_diagonal_patch_strand_b t x IN
               tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_patch_strand_d t)) /\
    tr_tensor_diagonal_patch_local X (FST e) (tr_tensor_diagonal_patch_strand_a t) /\
    tr_tensor_diagonal_patch_local X (SND e) (tr_tensor_diagonal_patch_strand_b t)`;;

let tr_tensor_diagonal_patch_strand_ok = new_definition
 `tr_tensor_diagonal_patch_strand_ok (t:(A)tr_tensor_diagonal_patch_strand) x <=>
    tr_tensor_diagonal_patch_strand_a t x = tr_tensor_diagonal_patch_strand_b t x`;;

let tr_tensor_diagonal_patch_pack = new_definition
 `tr_tensor_diagonal_patch_pack a (p:num#num) = FST p + 2 EXP a * SND p`;;

let TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_INJ = prove
 (`!a x y x' y'.
     x < 2 EXP a /\ x' < 2 EXP a
     ==> (tr_tensor_diagonal_patch_pack a (x,y) = tr_tensor_diagonal_patch_pack a (x',y') <=>
          x = x' /\ y = y')`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_pack; DIVMOD_UNIQ]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_LT = prove
 (`!a b x y. x < 2 EXP a /\ y < 2 EXP b ==> tr_tensor_diagonal_patch_pack a (x,y) < 2 EXP (a + b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_pack; EXP_ADD] THEN
  TRANS_TAC LTE_TRANS `2 EXP a * (y + 1)` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_PATCH_PACK = prove
 (`!a b. BIJ (tr_tensor_diagonal_patch_pack a)
             (tr_tensor_diagonal_crossing_label a CROSS tr_tensor_diagonal_crossing_label b)
             (tr_tensor_diagonal_crossing_label (a + b))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS;
    tr_tensor_diagonal_crossing_label; IN_ELIM_THM; TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_LT;
    PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_INJ];
    ALL_TAC] THEN
  X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`z MOD 2 EXP a`; `z DIV 2 EXP a`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_pack; RDIV_LT_EQ; EXP_ADD]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAND_COMBINE = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) e s t.
     tr_tensor_diagonal_patch_strand X e s /\ tr_tensor_diagonal_patch_strand X e t
     ==> ?u. tr_tensor_diagonal_patch_strand X e u /\
             tr_tensor_diagonal_patch_strand_d u =
             tr_tensor_diagonal_patch_strand_d s + tr_tensor_diagonal_patch_strand_d t /\
             !x. x IN tr_tensor_diagonal_patch_space_el X
                 ==> (tr_tensor_diagonal_patch_strand_ok u x <=>
                      tr_tensor_diagonal_patch_strand_ok s x /\ tr_tensor_diagonal_patch_strand_ok t x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_crossing_label; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_mk_strand
     (tr_tensor_diagonal_patch_strand_d s + tr_tensor_diagonal_patch_strand_d t)
     (\x:A. tr_tensor_diagonal_patch_pack (tr_tensor_diagonal_patch_strand_d s)
              (tr_tensor_diagonal_patch_strand_a s x, tr_tensor_diagonal_patch_strand_a t x))
     (\x:A. tr_tensor_diagonal_patch_pack (tr_tensor_diagonal_patch_strand_d s)
              (tr_tensor_diagonal_patch_strand_b s x, tr_tensor_diagonal_patch_strand_b t x))` THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_strand_d; tr_tensor_diagonal_patch_strand_a;
    tr_tensor_diagonal_patch_strand_b; tr_tensor_diagonal_patch_strand_ok;
    TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_LT; TR_TENSOR_DIAGONAL_PATCH_POLY_PACK_INJ;
    tr_tensor_diagonal_patch_local]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAND_SPLIT = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) e s k.
     tr_tensor_diagonal_patch_strand X e s /\ k <= tr_tensor_diagonal_patch_strand_d s
     ==> ?a b t. (!x. x IN tr_tensor_diagonal_patch_space_el X
                      ==> a x IN tr_tensor_diagonal_crossing_label k /\
                          b x IN tr_tensor_diagonal_crossing_label k) /\
                 tr_tensor_diagonal_patch_local X (FST e) a /\
                 tr_tensor_diagonal_patch_local X (SND e) b /\
                 tr_tensor_diagonal_patch_strand X e t /\
                 tr_tensor_diagonal_patch_strand_d s = tr_tensor_diagonal_patch_strand_d t + k /\
                 !x. x IN tr_tensor_diagonal_patch_space_el X
                     ==> (tr_tensor_diagonal_patch_strand_ok s x <=>
                          tr_tensor_diagonal_patch_strand_ok t x /\ a x = b x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_crossing_label; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\x:A. tr_tensor_diagonal_patch_strand_a s x MOD 2 EXP k`;
    `\x:A. tr_tensor_diagonal_patch_strand_b s x MOD 2 EXP k`;
    `tr_tensor_diagonal_patch_mk_strand (tr_tensor_diagonal_patch_strand_d s - k)
       (\x:A. tr_tensor_diagonal_patch_strand_a s x DIV 2 EXP k)
       (\x:A. tr_tensor_diagonal_patch_strand_b s x DIV 2 EXP k)`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_strand_d; tr_tensor_diagonal_patch_strand_a;
    tr_tensor_diagonal_patch_strand_b; tr_tensor_diagonal_patch_strand_ok; RDIV_LT_EQ;
    EXP_ADD; tr_tensor_diagonal_patch_local; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Webs.                                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_web = new_definition
 `tr_tensor_diagonal_patch_web N (X:(A)tr_tensor_diagonal_patch_space)
      (W:num#num->(A)tr_tensor_diagonal_patch_strand) <=>
    !e. e IN tr_tensor_diagonal_patch_edge N ==> tr_tensor_diagonal_patch_strand X e (W e)`;;

let tr_tensor_diagonal_patch_web_d = new_definition
 `tr_tensor_diagonal_patch_web_d (W:num#num->(A)tr_tensor_diagonal_patch_strand) e =
    tr_tensor_diagonal_patch_strand_d (W e)`;;

let tr_tensor_diagonal_patch_web_ok = new_definition
 `tr_tensor_diagonal_patch_web_ok N (W:num#num->(A)tr_tensor_diagonal_patch_strand) x <=>
    !e. e IN tr_tensor_diagonal_patch_edge N ==> tr_tensor_diagonal_patch_strand_ok (W e) x`;;

let tr_tensor_diagonal_patch_web_cost = new_definition
 `tr_tensor_diagonal_patch_web_cost N (W:num#num->(A)tr_tensor_diagonal_patch_strand) f =
    nsum (tr_tensor_diagonal_patch_edge N) (\e. tr_tensor_diagonal_patch_web_d W e * f e)`;;

let tr_tensor_diagonal_patch_web_pull = new_definition
 `tr_tensor_diagonal_patch_web_pull (W:num#num->(A)tr_tensor_diagonal_patch_strand) (p:B->A) =
    \e. tr_tensor_diagonal_patch_mk_strand (tr_tensor_diagonal_patch_strand_d (W e))
          (\y. tr_tensor_diagonal_patch_strand_a (W e) (p y))
          (\y. tr_tensor_diagonal_patch_strand_b (W e) (p y))`;;

let TR_TENSOR_DIAGONAL_PATCH_WEB_PULL = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) W p.
     tr_tensor_diagonal_patch_web N X W /\ tr_tensor_diagonal_patch_preserves Y X p
     ==> tr_tensor_diagonal_patch_web N Y (tr_tensor_diagonal_patch_web_pull W p)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_web; tr_tensor_diagonal_patch_web_pull;
    tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_strand_d;
    tr_tensor_diagonal_patch_strand_a; tr_tensor_diagonal_patch_strand_b;
    tr_tensor_diagonal_patch_preserves; tr_tensor_diagonal_patch_local]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_D_PULL = prove
 (`!(W:num#num->(A)tr_tensor_diagonal_patch_strand) (p:B->A) e.
     tr_tensor_diagonal_patch_web_d (tr_tensor_diagonal_patch_web_pull W p) e =
     tr_tensor_diagonal_patch_web_d W e`,
  REWRITE_TAC[tr_tensor_diagonal_patch_web_d; tr_tensor_diagonal_patch_web_pull;
              tr_tensor_diagonal_patch_strand_d]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_OK_PULL = prove
 (`!N (W:num#num->(A)tr_tensor_diagonal_patch_strand) (p:B->A) y.
     tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_web_pull W p) y <=>
     tr_tensor_diagonal_patch_web_ok N W (p y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_web_ok; tr_tensor_diagonal_patch_web_pull;
              tr_tensor_diagonal_patch_strand_ok; tr_tensor_diagonal_patch_strand_a;
              tr_tensor_diagonal_patch_strand_b]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_COST_PULL = prove
 (`!N (W:num#num->(A)tr_tensor_diagonal_patch_strand) (p:B->A) f.
     tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_web_pull W p) f =
     tr_tensor_diagonal_patch_web_cost N W f`,
  REWRITE_TAC[tr_tensor_diagonal_patch_web_cost; TR_TENSOR_DIAGONAL_PATCH_WEB_D_PULL]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_ZERO = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space).
     ?W. tr_tensor_diagonal_patch_web N X W /\ (!x. tr_tensor_diagonal_patch_web_ok N W x) /\
         !f. tr_tensor_diagonal_patch_web_cost N W f = 0`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `\e:num#num. tr_tensor_diagonal_patch_mk_strand 0 (\x:A. 0) (\x:A. 0)` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_web; tr_tensor_diagonal_patch_web_ok;
    tr_tensor_diagonal_patch_web_cost; tr_tensor_diagonal_patch_web_d;
    tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_strand_ok;
    tr_tensor_diagonal_patch_strand_d; tr_tensor_diagonal_patch_strand_a;
    tr_tensor_diagonal_patch_strand_b; tr_tensor_diagonal_patch_local;
    tr_tensor_diagonal_crossing_label; IN_ELIM_THM; MULT_CLAUSES; NSUM_0; COND_ID; ARITH]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_CHANGE = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) V W e k P.
     e IN tr_tensor_diagonal_patch_edge N /\
     (!p. ~(p = e) ==> V p = W p) /\
     tr_tensor_diagonal_patch_strand_d (V e) = tr_tensor_diagonal_patch_strand_d (W e) + k /\
     (!x. x IN tr_tensor_diagonal_patch_space_el X
          ==> (tr_tensor_diagonal_patch_strand_ok (V e) x <=>
               tr_tensor_diagonal_patch_strand_ok (W e) x /\ P x))
     ==> (!x. x IN tr_tensor_diagonal_patch_space_el X
              ==> (tr_tensor_diagonal_patch_web_ok N V x <=> tr_tensor_diagonal_patch_web_ok N W x /\ P x)) /\
         (!f. tr_tensor_diagonal_patch_web_cost N V f = tr_tensor_diagonal_patch_web_cost N W f + k * f e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_web_ok];
    X_GEN_TAC `f:num#num->num` THEN REWRITE_TAC[tr_tensor_diagonal_patch_web_cost] THEN
    SUBGOAL_THEN
     `!p. tr_tensor_diagonal_patch_web_d (V:num#num->(A)tr_tensor_diagonal_patch_strand) p * f p =
          tr_tensor_diagonal_patch_web_d (W:num#num->(A)tr_tensor_diagonal_patch_strand) p * f p +
          (if p = e then k * f e else 0)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_patch_web_d];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NSUM_ADD; TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE; NSUM_DELTA]]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_ADD = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W e t.
     tr_tensor_diagonal_patch_web N X W /\ e IN tr_tensor_diagonal_patch_edge N /\
     tr_tensor_diagonal_patch_strand X e t
     ==> ?V. tr_tensor_diagonal_patch_web N X V /\
             (!x. x IN tr_tensor_diagonal_patch_space_el X
                  ==> (tr_tensor_diagonal_patch_web_ok N V x <=>
                       tr_tensor_diagonal_patch_web_ok N W x /\ tr_tensor_diagonal_patch_strand_ok t x)) /\
             (!f. tr_tensor_diagonal_patch_web_cost N V f =
                  tr_tensor_diagonal_patch_web_cost N W f + tr_tensor_diagonal_patch_strand_d t * f e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:(A)tr_tensor_diagonal_patch_space`; `e:num#num`;
                 `(W:num#num->(A)tr_tensor_diagonal_patch_strand) e`;
                 `t:(A)tr_tensor_diagonal_patch_strand`] TR_TENSOR_DIAGONAL_PATCH_STRAND_COMBINE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[tr_tensor_diagonal_patch_web]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(A)tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\p:num#num. if p = e then u else (W:num#num->(A)tr_tensor_diagonal_patch_strand) p` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_web];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLY_CHANGE THEN ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_SPLIT = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W e k.
     tr_tensor_diagonal_patch_web N X W /\ e IN tr_tensor_diagonal_patch_edge N /\
     k <= tr_tensor_diagonal_patch_web_d W e
     ==> ?a b V. (!x. x IN tr_tensor_diagonal_patch_space_el X
                      ==> a x IN tr_tensor_diagonal_crossing_label k /\
                          b x IN tr_tensor_diagonal_crossing_label k) /\
                 tr_tensor_diagonal_patch_local X (FST e) a /\
                 tr_tensor_diagonal_patch_local X (SND e) b /\
                 tr_tensor_diagonal_patch_web N X V /\
                 (!p. p IN tr_tensor_diagonal_patch_edge N /\ ~(p = e)
                      ==> tr_tensor_diagonal_patch_web_d V p = tr_tensor_diagonal_patch_web_d W p) /\
                 (!x. x IN tr_tensor_diagonal_patch_space_el X
                      ==> (tr_tensor_diagonal_patch_web_ok N W x <=>
                           tr_tensor_diagonal_patch_web_ok N V x /\ a x = b x)) /\
                 (!f. tr_tensor_diagonal_patch_web_cost N W f =
                      tr_tensor_diagonal_patch_web_cost N V f + k * f e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:(A)tr_tensor_diagonal_patch_space`; `e:num#num`;
                 `(W:num#num->(A)tr_tensor_diagonal_patch_strand) e`; `k:num`]
         TR_TENSOR_DIAGONAL_PATCH_STRAND_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_web; tr_tensor_diagonal_patch_web_d]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->num` (X_CHOOSE_THEN `b:A->num`
    (X_CHOOSE_THEN `t:(A)tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`a:A->num`; `b:A->num`;
    `\p:num#num. if p = e then t else (W:num#num->(A)tr_tensor_diagonal_patch_strand) p`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_web];
    ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[tr_tensor_diagonal_patch_web_d]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLY_CHANGE THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

(* Labels of the strands crossing a cut.                                     *)

let tr_tensor_diagonal_patch_web_Tag = new_definition
 `tr_tensor_diagonal_patch_web_Tag N (W:num#num->(A)tr_tensor_diagonal_patch_strand) S =
    cartesian_product {e | e IN tr_tensor_diagonal_patch_edge N /\ tr_tensor_diagonal_patch_edge_cuts S e}
      (\e. tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_patch_web_d W e))`;;

let TR_TENSOR_DIAGONAL_PATCH_POLY_NPRODUCT_EXP = prove
 (`!f (s:A->bool). FINITE s ==> nproduct s (\i. 2 EXP f i) = 2 EXP nsum s f`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NSUM_CLAUSES; NPRODUCT_CLAUSES; EXP; EXP_ADD]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_CARD_TAG = prove
 (`!N (W:num#num->(A)tr_tensor_diagonal_patch_strand) S.
     FINITE (tr_tensor_diagonal_patch_web_Tag N W S) /\
     CARD (tr_tensor_diagonal_patch_web_Tag N W S) =
     2 EXP nsum (tr_tensor_diagonal_patch_edge N)
             (\e. if tr_tensor_diagonal_patch_edge_cuts S e then tr_tensor_diagonal_patch_web_d W e else 0)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_web_Tag; FINITE_RESTRICT;
    TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE; tr_tensor_diagonal_crossing_label; FINITE_NUMSEG_LT;
    FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_MAP_CARD_CP; CARD_NUMSEG_LT;
    TR_TENSOR_DIAGONAL_PATCH_POLY_NPRODUCT_EXP; NSUM_RESTRICT_SET]);;

let tr_tensor_diagonal_patch_web_tag = new_definition
 `tr_tensor_diagonal_patch_web_tag N (W:num#num->(A)tr_tensor_diagonal_patch_strand) S (x:A) =
    RESTRICTION {e | e IN tr_tensor_diagonal_patch_edge N /\ tr_tensor_diagonal_patch_edge_cuts S e}
      (\e. tr_tensor_diagonal_patch_strand_a (W e) x)`;;

let TR_TENSOR_DIAGONAL_PATCH_WEB_TAG_IN = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W S x.
     tr_tensor_diagonal_patch_web N X W /\ x IN tr_tensor_diagonal_patch_space_el X
     ==> tr_tensor_diagonal_patch_web_tag N W S x IN tr_tensor_diagonal_patch_web_Tag N W S`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_web_tag; tr_tensor_diagonal_patch_web_Tag;
    RESTRICTION_IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_patch_web;
    tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_web_d]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_RECT = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W S t x y.
     tr_tensor_diagonal_patch_space X /\ tr_tensor_diagonal_patch_web N X W /\
     x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X /\
     (tr_tensor_diagonal_patch_web_ok N W x /\ tr_tensor_diagonal_patch_web_tag N W S x = t) /\
     (tr_tensor_diagonal_patch_web_ok N W y /\ tr_tensor_diagonal_patch_web_tag N W S y = t)
     ==> tr_tensor_diagonal_patch_web_ok N W (tr_tensor_diagonal_patch_space_mix X S x y) /\
         tr_tensor_diagonal_patch_web_tag N W S (tr_tensor_diagonal_patch_space_mix X S x y) = t`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[tr_tensor_diagonal_patch_web_tag; RESTRICTION_EXTENSION;
    tr_tensor_diagonal_patch_web; tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_local;
    tr_tensor_diagonal_patch_web_ok; tr_tensor_diagonal_patch_strand_ok;
    tr_tensor_diagonal_patch_edge_cuts]);;

let tr_tensor_diagonal_patch_web_fat = new_definition
 `tr_tensor_diagonal_patch_web_fat N (W:num#num->(A)tr_tensor_diagonal_patch_strand) k a b <=>
    ?e. e IN tr_tensor_diagonal_patch_edge N /\ FST e = a /\ SND e = b /\
        k <= tr_tensor_diagonal_patch_web_d W e`;;

(* ------------------------------------------------------------------------- *)
(* Incidence, bands, potential and energy.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_inc = new_definition
 `tr_tensor_diagonal_patch_inc (i:num) (e:num#num) =
    (if i = FST e then 1 else 0) + (if i = SND e then 1 else 0)`;;

let tr_tensor_diagonal_patch_band = new_definition
 `tr_tensor_diagonal_patch_band a b = \i:num. a <= i /\ i < b`;;

let tr_tensor_diagonal_patch_potential = new_definition
 `tr_tensor_diagonal_patch_potential N (e:num#num) = (SND e - FST e) * (N - (SND e - FST e))`;;

let TR_TENSOR_DIAGONAL_PATCH_THIN_CUT_BOUND = prove
 (`!N (W:num#num->(A)tr_tensor_diagonal_patch_strand) k a b.
     tr_tensor_diagonal_patch_allowed (tr_tensor_diagonal_patch_web_fat N W k) a b
     ==> nsum (tr_tensor_diagonal_patch_edge N)
           (\e. if tr_tensor_diagonal_patch_edge_cuts (tr_tensor_diagonal_patch_band a b) e
                then tr_tensor_diagonal_patch_web_d W e else 0) <=
         tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc a) +
         tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc b) + (N * N) * k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE) THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS `nsum (tr_tensor_diagonal_patch_edge N) (\e. tr_tensor_diagonal_patch_web_d
    (W:num#num->(A)tr_tensor_diagonal_patch_strand) e * tr_tensor_diagonal_patch_inc a e +
    tr_tensor_diagonal_patch_web_d W e * tr_tensor_diagonal_patch_inc b e + k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_edge; IN_ELIM_PAIR_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    ASM_CASES_TAC `k <= tr_tensor_diagonal_patch_web_d (W:num#num->(A)tr_tensor_diagonal_patch_strand) (i,j)`
    THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `tr_tensor_diagonal_patch_allowed
                   (tr_tensor_diagonal_patch_web_fat N (W:num#num->(A)tr_tensor_diagonal_patch_strand) k) a b` THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_allowed] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_patch_web_fat] THEN EXISTS_TAC `(i:num,j:num)` THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_patch_edge; IN_ELIM_PAIR_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_edge_cuts; tr_tensor_diagonal_patch_band;
      tr_tensor_diagonal_patch_inc];
    ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST; tr_tensor_diagonal_patch_web_cost] THEN
    MATCH_MP_TAC(ARITH_RULE `c <= d ==> a + b + c <= a + b + d:num`) THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let TR_TENSOR_DIAGONAL_PATCH_POTENTIAL_LE = prove
 (`!N e. e IN tr_tensor_diagonal_patch_edge N ==> tr_tensor_diagonal_patch_potential N e <= N * N`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_potential]);;

let TR_TENSOR_DIAGONAL_PATCH_ENERGY_LE = prove
 (`!N (W:num#num->(A)tr_tensor_diagonal_patch_strand) d.
     (!i. tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc i) <= d)
     ==> tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_potential N) <=
         (N * N) * (d * (N * N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` TR_TENSOR_DIAGONAL_PATCH_CARD_EDGE) THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [tr_tensor_diagonal_patch_web_cost] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `nsum (tr_tensor_diagonal_patch_edge N) (\e:num#num. d * (N * N))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POTENTIAL_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_patch_web_cost N (W:num#num->(A)tr_tensor_diagonal_patch_strand)
                  (tr_tensor_diagonal_patch_inc (FST (e:num#num)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_patch_web_d (W:num#num->(A)tr_tensor_diagonal_patch_strand) e *
                tr_tensor_diagonal_patch_inc (FST e) e` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_patch_inc] THEN COND_CASES_TAC THEN ARITH_TAC;
      REWRITE_TAC[tr_tensor_diagonal_patch_web_cost] THEN
      ASM_SMT_TAC[NSUM_SUBSET_SIMPLE; NSUM_SING]];
    ASM_SIMP_TAC[NSUM_CONST; LE_MULT_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* Terminals and polygons.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_terminal = new_definition
 `tr_tensor_diagonal_patch_terminal w s =
    tr_tensor_diagonal_patch_space_family {i:num | i < s} (\i. i) (\i. tr_tensor_diagonal_patch_msg w)`;;

let TR_TENSOR_DIAGONAL_PATCH_TERMINAL = prove
 (`!w s. tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_terminal w s) /\
         tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_terminal w s) =
         tr_tensor_diagonal_patch_bdy w s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_terminal] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_SPACE_FAMILY; FINITE_NUMSEG_LT;
    tr_tensor_diagonal_patch_msg; tr_tensor_diagonal_crossing_label; FINITE_CROSS;
    tr_tensor_diagonal_patch_space_family; tr_tensor_diagonal_patch_space_el;
    tr_tensor_diagonal_patch_bdy]);;

let tr_tensor_diagonal_patch_joint = new_definition
 `tr_tensor_diagonal_patch_joint w s (X:(A)tr_tensor_diagonal_patch_space) =
    tr_tensor_diagonal_patch_space_prod (tr_tensor_diagonal_patch_terminal w s) X`;;

let tr_tensor_diagonal_patch_polygon_INDUCT,tr_tensor_diagonal_patch_polygon_RECURSION = define_type
 "tr_tensor_diagonal_patch_polygon =
    tr_tensor_diagonal_patch_mk_polygon ((A)tr_tensor_diagonal_patch_space)
      (num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand) ((num->num#num)#A->int)";;

let tr_tensor_diagonal_patch_polygon_omega = define
 `tr_tensor_diagonal_patch_polygon_omega
    (tr_tensor_diagonal_patch_mk_polygon (om:(A)tr_tensor_diagonal_patch_space) wb g) = om`;;

let tr_tensor_diagonal_patch_polygon_web = define
 `tr_tensor_diagonal_patch_polygon_web
    (tr_tensor_diagonal_patch_mk_polygon (om:(A)tr_tensor_diagonal_patch_space) wb g) = wb`;;

let tr_tensor_diagonal_patch_polygon_g = define
 `tr_tensor_diagonal_patch_polygon_g
    (tr_tensor_diagonal_patch_mk_polygon (om:(A)tr_tensor_diagonal_patch_space) wb g) = g`;;

let tr_tensor_diagonal_patch_polygon = new_definition
 `tr_tensor_diagonal_patch_polygon N w s (P:(A)tr_tensor_diagonal_patch_polygon) <=>
    tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_polygon_omega P) /\
    tr_tensor_diagonal_patch_web N (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (tr_tensor_diagonal_patch_polygon_web P) /\
    tr_tensor_diagonal_patch_separable
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (tr_tensor_diagonal_patch_polygon_g P)`;;

(* Summing out a space and masking preserve the rectangle identity.         *)

let TR_TENSOR_DIAGONAL_PATCH_POLY_ISUM_MUL_CROSS = prove
 (`!(s:A->bool) (t:B->bool) f g.
     FINITE s /\ FINITE t
     ==> isum s f * isum t g = isum (s CROSS t) (\z. f (FST z) * g (SND z))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL; ISUM_ISUM_PRODUCT; GSYM CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_INVOLUTION = prove
 (`!(p:A->A) s. (!x. x IN s ==> p x IN s /\ p (p x) = x)
                ==> (!x. x IN s ==> p x IN s) /\ (!y. y IN s ==> ?!x. x IN s /\ p x = y)`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_AT_TRACE = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) S g.
     tr_tensor_diagonal_patch_space Y /\
     tr_tensor_diagonal_patch_separable_at (tr_tensor_diagonal_patch_space_prod X Y) S g
     ==> tr_tensor_diagonal_patch_separable_at X S
           (\x. isum (tr_tensor_diagonal_patch_space_el Y) (\y. g (x,y)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_separable_at; tr_tensor_diagonal_patch_space_prod;
              tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix;
              tr_tensor_diagonal_patch_space; FORALL_PAIR_THM; IN_CROSS] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_ISUM_MUL_CROSS] THEN
  MP_TAC(ISPECL
   [`\z:B#B. (g:A#B->int) (tr_tensor_diagonal_patch_space_mix X S x x',FST z) *
              g (tr_tensor_diagonal_patch_space_mix X S x' x,SND z)`;
    `\z:B#B. tr_tensor_diagonal_patch_space_mix (Y:(B)tr_tensor_diagonal_patch_space) S (FST z) (SND z),
             tr_tensor_diagonal_patch_space_mix Y S (SND z) (FST z)`;
    `tr_tensor_diagonal_patch_space_el (Y:(B)tr_tensor_diagonal_patch_space) CROSS
     tr_tensor_diagonal_patch_space_el Y`] ISUM_BIJECTION) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLY_INVOLUTION THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ISUM_EQ; IN_CROSS; o_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_AT_MASK = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) S g P.
     tr_tensor_diagonal_patch_space X /\ tr_tensor_diagonal_patch_separable_at X S g /\
     (!x y. x IN tr_tensor_diagonal_patch_space_el X /\ y IN tr_tensor_diagonal_patch_space_el X /\
            P x /\ P y ==> P (tr_tensor_diagonal_patch_space_mix X S x y))
     ==> tr_tensor_diagonal_patch_separable_at X S (\x. if P x then g x else &0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_separable_at; tr_tensor_diagonal_patch_space]);;

let tr_tensor_diagonal_patch_polygon_eval = new_definition
 `tr_tensor_diagonal_patch_polygon_eval N (P:(A)tr_tensor_diagonal_patch_polygon) (x:num->num#num) =
    isum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P))
      (\y. if tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_web P) (x,y)
           then tr_tensor_diagonal_patch_polygon_g P (x,y) else &0)`;;

let tr_tensor_diagonal_patch_polygon_small = new_definition
 `tr_tensor_diagonal_patch_polygon_small N w s (P:(A)tr_tensor_diagonal_patch_polygon) C <=>
    CARD (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P)) <= 2 EXP (C * w) /\
    (!z. z IN tr_tensor_diagonal_patch_space_el
                (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
         ==> abs (tr_tensor_diagonal_patch_polygon_g P z) <= &2 pow (C * w)) /\
    (!i. tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_web P)
           (tr_tensor_diagonal_patch_inc i) <= 32 * w)`;;

let tr_tensor_diagonal_patch_polygon_energy = new_definition
 `tr_tensor_diagonal_patch_polygon_energy N (P:(A)tr_tensor_diagonal_patch_polygon) =
    tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_web P)
      (tr_tensor_diagonal_patch_potential N)`;;

let TR_TENSOR_DIAGONAL_PATCH_POLY_TERMINAL_MIX = prove
 (`!w s S x y. tr_tensor_diagonal_patch_space_mix (tr_tensor_diagonal_patch_terminal w s) S x y =
               (\i. if S i then x i else y i)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_terminal; tr_tensor_diagonal_patch_space_family;
              tr_tensor_diagonal_patch_space_mix]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT = prove
 (`!w s (X:(A)tr_tensor_diagonal_patch_space).
     tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s X) =
     tr_tensor_diagonal_patch_bdy w s CROSS tr_tensor_diagonal_patch_space_el X /\
     (!S z z'. tr_tensor_diagonal_patch_space_mix (tr_tensor_diagonal_patch_joint w s X) S z z' =
               (tr_tensor_diagonal_patch_space_mix (tr_tensor_diagonal_patch_terminal w s) S (FST z) (FST z'),
                tr_tensor_diagonal_patch_space_mix X S (SND z) (SND z'))) /\
     (tr_tensor_diagonal_patch_space X
      ==> tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_joint w s X))`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_el; TR_TENSOR_DIAGONAL_PATCH_TERMINAL;
    tr_tensor_diagonal_patch_space_mix; TR_TENSOR_DIAGONAL_PATCH_SPACE_PROD]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_SPLICE_MIX = prove
 (`!w s a b x y.
     x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_bdy w s
     ==> tr_tensor_diagonal_patch_splice (tr_tensor_diagonal_patch_interval s a b) x y =
         tr_tensor_diagonal_patch_space_mix (tr_tensor_diagonal_patch_terminal w s)
           (tr_tensor_diagonal_patch_band a b) x y`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_TERMINAL_MIX; tr_tensor_diagonal_patch_splice;
              tr_tensor_diagonal_patch_band; tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_MEM_INTERVAL]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_SUM_BOUND = prove
 (`!w s (Om:(A)tr_tensor_diagonal_patch_space) gg C q x.
     tr_tensor_diagonal_patch_space Om /\
     CARD (tr_tensor_diagonal_patch_space_el Om) <= 2 EXP (C * w) /\
     (!z. z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om)
          ==> abs (gg z) <= &2 pow (C * w)) /\
     x IN tr_tensor_diagonal_patch_bdy w s
     ==> abs (isum (tr_tensor_diagonal_patch_space_el Om) (\y. if q y then gg (x,y) else &0))
         <= &2 pow ((2 * C) * w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT; IN_CROSS; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_patch_space]; ALL_TAC] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `isum (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))
                (\y. abs (if q y then (gg:(num->num#num)#A->int) (x,y) else &0))` THEN
  ASM_SIMP_TAC[ISUM_ABS] THEN
  TRANS_TAC INT_LE_TRANS `(&(CARD (tr_tensor_diagonal_patch_space_el
    (Om:(A)tr_tensor_diagonal_patch_space))):int) * &2 pow (C * w)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_BOUND];
    REWRITE_TAC[ARITH_RULE `(2 * C) * w = C * w + C * w`; INT_POW_ADD] THEN
    ASM_SIMP_TAC[INT_LE_RMUL; INT_OF_NUM_POW; INT_OF_NUM_LE; INT_POS]]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_TO_NUM_CORE = prove
 (`!N w s (Om:(A)tr_tensor_diagonal_patch_space) Wb gg.
     tr_tensor_diagonal_patch_space Om /\
     tr_tensor_diagonal_patch_web N (tr_tensor_diagonal_patch_joint w s Om) Wb /\
     tr_tensor_diagonal_patch_separable (tr_tensor_diagonal_patch_joint w s Om) gg
     ==> ?(Om':(num)tr_tensor_diagonal_patch_space) Wb' gg'.
           tr_tensor_diagonal_patch_space Om' /\
           tr_tensor_diagonal_patch_web N (tr_tensor_diagonal_patch_joint w s Om') Wb' /\
           tr_tensor_diagonal_patch_separable (tr_tensor_diagonal_patch_joint w s Om') gg' /\
           (!x. isum (tr_tensor_diagonal_patch_space_el Om')
                  (\y. if tr_tensor_diagonal_patch_web_ok N Wb' (x,y) then gg' (x,y) else &0) =
                isum (tr_tensor_diagonal_patch_space_el Om)
                  (\y. if tr_tensor_diagonal_patch_web_ok N Wb (x,y) then gg (x,y) else &0)) /\
           CARD (tr_tensor_diagonal_patch_space_el Om') = CARD (tr_tensor_diagonal_patch_space_el Om) /\
           (!B. (!z. z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om')
                     ==> abs (gg' z) <= B) <=>
                (!z. z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om)
                     ==> abs (gg z) <= B)) /\
           (!e. tr_tensor_diagonal_patch_web_d Wb' e = tr_tensor_diagonal_patch_web_d Wb e) /\
           (!f. tr_tensor_diagonal_patch_web_cost N Wb' f = tr_tensor_diagonal_patch_web_cost N Wb f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_patch_space]; ALL_TAC] THEN
  MP_TAC(ISPEC `tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space)`
         FINITE_IMP_COUNTABLE) THEN
  ASM_REWRITE_TAC[COUNTABLE; ge_c; le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `enc:A->num` ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `dec:num->A` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_space
      (tr_tensor_diagonal_patch_mk_space (IMAGE (enc:A->num) (tr_tensor_diagonal_patch_space_el Om))
         (\S m m'. enc (tr_tensor_diagonal_patch_space_mix Om S ((dec:num->A) m) (dec m'))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_patch_space (Om:(A)tr_tensor_diagonal_patch_space)` THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_space; tr_tensor_diagonal_patch_space_el;
                tr_tensor_diagonal_patch_space_mix] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_preserves
      (tr_tensor_diagonal_patch_joint w s
        (tr_tensor_diagonal_patch_mk_space (IMAGE (enc:A->num) (tr_tensor_diagonal_patch_space_el Om))
           (\S m m'. enc (tr_tensor_diagonal_patch_space_mix Om S ((dec:num->A) m) (dec m')))))
      (tr_tensor_diagonal_patch_joint w s Om)
      (\z:(num->num#num)#num. FST z,dec (SND z))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_patch_space (Om:(A)tr_tensor_diagonal_patch_space)` THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_space] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_preserves; TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT;
      tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix; FORALL_PAIR_THM;
      IN_CROSS; PAIR_EQ; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_diagonal_patch_mk_space (IMAGE (enc:A->num) (tr_tensor_diagonal_patch_space_el Om))
       (\S m m'. enc (tr_tensor_diagonal_patch_space_mix Om S ((dec:num->A) m) (dec m')))`;
    `tr_tensor_diagonal_patch_web_pull (Wb:num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand)
       (\z:(num->num#num)#num. FST z,(dec:num->A) (SND z))`;
    `\z:(num->num#num)#num. (gg:(num->num#num)#A->int) (FST z,(dec:num->A) (SND z))`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_D_PULL; TR_TENSOR_DIAGONAL_PATCH_WEB_COST_PULL;
                  TR_TENSOR_DIAGONAL_PATCH_WEB_OK_PULL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_PULL];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_PULL];
    ASM_SMT_TAC[tr_tensor_diagonal_patch_space_el; ISUM_IMAGE; ISUM_EQ; o_THM];
    ASM_SMT_TAC[tr_tensor_diagonal_patch_space_el; CARD_IMAGE_INJ];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT; tr_tensor_diagonal_patch_space_el;
      FORALL_PAIR_THM; IN_CROSS; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon).
     tr_tensor_diagonal_patch_polygon N w s P
     ==> ?Q:(num)tr_tensor_diagonal_patch_polygon.
           tr_tensor_diagonal_patch_polygon N w s Q /\
           (!x. x IN tr_tensor_diagonal_patch_bdy w s
                ==> tr_tensor_diagonal_patch_polygon_eval N Q x = tr_tensor_diagonal_patch_polygon_eval N P x) /\
           (!C. tr_tensor_diagonal_patch_polygon_small N w s Q C <=>
                tr_tensor_diagonal_patch_polygon_small N w s P C) /\
           (!e. tr_tensor_diagonal_patch_web_d (tr_tensor_diagonal_patch_polygon_web Q) e =
                tr_tensor_diagonal_patch_web_d (tr_tensor_diagonal_patch_polygon_web P) e) /\
           tr_tensor_diagonal_patch_polygon_energy N Q = tr_tensor_diagonal_patch_polygon_energy N P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_polygon] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `s:num`;
                 `tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `tr_tensor_diagonal_patch_polygon_web (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `tr_tensor_diagonal_patch_polygon_g (P:(A)tr_tensor_diagonal_patch_polygon)`]
         TR_TENSOR_DIAGONAL_PATCH_POLY_TO_NUM_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Om':(num)tr_tensor_diagonal_patch_space`
   (X_CHOOSE_THEN `Wb':num#num->((num->num#num)#num)tr_tensor_diagonal_patch_strand`
    (X_CHOOSE_THEN `gg':(num->num#num)#num->int` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_mk_polygon (Om':(num)tr_tensor_diagonal_patch_space)
                (Wb':num#num->((num->num#num)#num)tr_tensor_diagonal_patch_strand)
                (gg':(num->num#num)#num->int)` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_patch_polygon_omega; tr_tensor_diagonal_patch_polygon_web;
                  tr_tensor_diagonal_patch_polygon_g; tr_tensor_diagonal_patch_polygon_eval;
                  tr_tensor_diagonal_patch_polygon_small; tr_tensor_diagonal_patch_polygon_energy]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_SUM_BOUND = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) C q x.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_small N w s P C /\
     x IN tr_tensor_diagonal_patch_bdy w s
     ==> abs (isum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P))
                (\y. if q y then tr_tensor_diagonal_patch_polygon_g P (x,y) else &0))
         <= &2 pow ((2 * C) * w)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_small] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLY_SUM_BOUND THEN
  EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_EVAL_BOUND = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) C x.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_small N w s P C /\
     x IN tr_tensor_diagonal_patch_bdy w s
     ==> abs (tr_tensor_diagonal_patch_polygon_eval N P x) <= &2 pow ((2 * C) * w)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_patch_polygon_eval;
    TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_SUM_BOUND]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_ISUM_DELTA = prove
 (`!s (a:A) (b:int). isum s (\x. if a = x then b else &0) = if a IN s then b else &0`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC[ISUM_DELTA]);;

let TR_TENSOR_DIAGONAL_PATCH_POLY_SPAN_CORE = prove
 (`!N w s (Om:(A)tr_tensor_diagonal_patch_space) Wb gg C a b k.
     tr_tensor_diagonal_patch_space Om /\
     tr_tensor_diagonal_patch_web N (tr_tensor_diagonal_patch_joint w s Om) Wb /\
     tr_tensor_diagonal_patch_separable (tr_tensor_diagonal_patch_joint w s Om) gg /\
     CARD (tr_tensor_diagonal_patch_space_el Om) <= 2 EXP (C * w) /\
     (!z. z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om)
          ==> abs (gg z) <= &2 pow (C * w)) /\
     (!i. tr_tensor_diagonal_patch_web_cost N Wb (tr_tensor_diagonal_patch_inc i) <= 32 * w) /\
     (N * N) * k <= w /\
     tr_tensor_diagonal_patch_allowed (tr_tensor_diagonal_patch_web_fat N Wb k) a b /\
     (2 * C) * w + 100 * w + 2 <= 2 EXP (35 * w)
     ==> tr_tensor_diagonal_patch_spanned w s
           (\x. isum (tr_tensor_diagonal_patch_space_el Om)
                  (\y. if tr_tensor_diagonal_patch_web_ok N Wb (x,y) then gg (x,y) else &0))
           (100 * w) (tr_tensor_diagonal_patch_interval s a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_patch_space]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`w:num`; `s:num`;
    `\x. isum (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))
           (\y. if tr_tensor_diagonal_patch_web_ok N Wb (x,y) then (gg:(num->num#num)#A->int) (x,y) else &0)`;
    `(2 * C) * w`; `100 * w`; `tr_tensor_diagonal_patch_interval s a b`;
    `tr_tensor_diagonal_patch_web_Tag N (Wb:num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand)
       (tr_tensor_diagonal_patch_band a b)`;
    `\t:num#num->num. \x:num->num#num.
       isum (tr_tensor_diagonal_patch_space_el (Om:(A)tr_tensor_diagonal_patch_space))
         (\y. if tr_tensor_diagonal_patch_web_ok N Wb (x,y) /\
                 tr_tensor_diagonal_patch_web_tag N Wb (tr_tensor_diagonal_patch_band a b) (x,y) = t
              then (gg:(num->num#num)#A->int) (x,y) else &0)`]
   TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_DECOMP) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_CARD_TAG] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_SWAP (rand w))) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_CARD_TAG] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ISUM_0; TR_TENSOR_DIAGONAL_PATCH_POLY_ISUM_DELTA] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_TAG_IN; TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT; IN_CROSS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLY_SUM_BOUND THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:num#num->num`; `x:num->num#num`; `x':num->num#num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_SPLICE_MIX] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_patch_terminal w s`; `Om:(A)tr_tensor_diagonal_patch_space`;
                   `tr_tensor_diagonal_patch_band a b`;
                   `\z. if tr_tensor_diagonal_patch_web_ok N Wb z /\
                           tr_tensor_diagonal_patch_web_tag N Wb (tr_tensor_diagonal_patch_band a b) z = t
                        then (gg:(num->num#num)#A->int) z else &0`]
           TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_AT_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_patch_joint] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_AT_MASK THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLY_JOINT; tr_tensor_diagonal_patch_separable;
        TR_TENSOR_DIAGONAL_PATCH_WEB_RECT];
      ASM_SMT_TAC[tr_tensor_diagonal_patch_separable_at; TR_TENSOR_DIAGONAL_PATCH_TERMINAL]];
    TRANS_TAC LE_TRANS `2 EXP (35 * w) * 2 EXP (65 * w)` THEN
    ASM_SMT_TAC[LE_MULT2; LE_EXP; TR_TENSOR_DIAGONAL_PATCH_THIN_CUT_BOUND; EXP_ADD]]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_INTERVAL_SPAN = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) C a b k.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_small N w s P C /\
     (N * N) * k <= w /\
     tr_tensor_diagonal_patch_allowed
       (tr_tensor_diagonal_patch_web_fat N (tr_tensor_diagonal_patch_polygon_web P) k) a b /\
     (2 * C) * w + 100 * w + 2 <= 2 EXP (35 * w)
     ==> tr_tensor_diagonal_patch_spanned w s (tr_tensor_diagonal_patch_polygon_eval N P) (100 * w)
           (tr_tensor_diagonal_patch_interval s a b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_small] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `s:num`;
                 `tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `tr_tensor_diagonal_patch_polygon_web (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `tr_tensor_diagonal_patch_polygon_g (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `C:num`; `a:num`; `b:num`; `k:num`] TR_TENSOR_DIAGONAL_PATCH_POLY_SPAN_CORE) THEN
  ASM_SMT_TAC[FUN_EQ_THM; tr_tensor_diagonal_patch_polygon_eval]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_THIN = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) C k.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_small N w s P C /\
     (N * N) * k <= w /\ 0 < s /\ s <= N /\
     (2 * C) * w + 100 * w + 2 <= 2 EXP (35 * w) /\
     tr_tensor_diagonal_patch_noncrossing
       (tr_tensor_diagonal_patch_web_fat N (tr_tensor_diagonal_patch_polygon_web P) k)
     ==> tr_tensor_diagonal_patch_thin w s (tr_tensor_diagonal_patch_polygon_eval N P) (100 * w)
           (list_of_seq (\i. i) s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_THIN_NONCROSSING THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`;
    `tr_tensor_diagonal_patch_web_fat N (tr_tensor_diagonal_patch_polygon_web (P:(A)tr_tensor_diagonal_patch_polygon)) k`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_patch_web_fat; tr_tensor_diagonal_patch_edge; IN_ELIM_THM] THEN
    MESON_TAC[SND];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_INTERVAL_SPAN]]);;
