(* ========================================================================= *)
(* Amalgamation of births. The pushout of two extensions has label space     *)
(* the pullback of the label spaces; squares paste, are unique up to         *)
(* isomorphism (hence determine the price) and exist subject to              *)
(* surjectivity. Hence any presentation of the contextual extension          *)
(* suffices to check a nominal bound (RH_BIRTH_NOMINAL_OF_EXISTS),           *)
(* composition adds errors (RH_BIRTH_BORN_TRANS) and births are stable       *)
(* under extension (RH_BIRTH_BORN_PUSH).                                     *)
(*                                                                           *)
(*   RH_BIRTH_HOM_REL, _HOM_PRICE_EQ              extensions                 *)
(*   RH_BIRTH_SQUARE_FLIP, _INJ, _SURJ, _PASTE, _ID, _PRICE_EQ,              *)
(*   _EXISTS_OF_SURJECTIVE                        squares                    *)
(*   RH_BIRTH_NOMINAL_OF_EXISTS, _INTERVAL, _PUSH nominal increments         *)
(*   RH_BIRTH_BORN_REFL, _MONO, _TRANS, _PUSH     births                     *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_birth_defs.ml (states are views,          *)
(* extensions are projections idx->idx, rh_birth_square includes that its    *)
(* arguments are states and extensions and commutes at all labels;           *)
(* rh_birth_nominal, rh_birth_born and rh_birth_can take the phantom         *)
(* coefficient types (:K) (:L)). Surjectivity of an extension f of S to Tv   *)
(* is surjectivity from the carrier of Tv onto the carrier of S. The         *)
(* statements about one cold price (RH_BIRTH_HOM_PRICE_EQ,                   *)
(* RH_BIRTH_SQUARE_PRICE_EQ) are polymorphic in the type of the field k;     *)
(* RH_BIRTH_NOMINAL_INTERVAL gives the increment for both phantom types.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_birth_defs.ml";;
needs "Tensor/rh_price_view_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extensions.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_HOM_REL = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f s x y.
        rh_birth_hom S Tv f /\ rh_view_rel (rh_view_center Tv) s x y
        ==> rh_view_rel (rh_view_center S) s (f x) (f y)`,
  REWRITE_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP] THEN MESON_TAC[]);;

let RH_BIRTH_HOM_PRICE_EQ = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f (k:K ring) P.
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        (!y. y IN rh_view_carrier S ==> ?x. x IN rh_view_carrier Tv /\ f x = y) /\
        (!s x y. x IN rh_view_carrier Tv /\ y IN rh_view_carrier Tv /\
                 rh_view_rel (rh_view_center S) s (f x) (f y)
                 ==> rh_view_rel (rh_view_center Tv) s x y) /\
        rh_cold_price k P
        ==> rh_price_center k P S = rh_price_center k P Tv`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_center] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_PRICE_COST_EQUIV THEN
  MAP_EVERY EXISTS_TAC [`rh_triv_av (k:K ring)`; `f:idx->idx`] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_PRICE; RH_VIEW_REL_CENTER; RING_1] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[rh_birth_state]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_birth_hom; rh_view_le;
    RH_VIEW_REL_COMAP] (ASSUME `rh_birth_hom (S:(real^2)view) Tv f`)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BIJ; INJ; SURJ] THEN
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`vec 0:real^2`; `x:idx`; `y:idx`] o
      check (fun th -> is_forall (concl th) &&
               free_in `rh_view_rel (rh_view_center (S:(real^2)view))`
                       (lhand(snd(strip_forall(concl th)))))) THEN
    ASM_SMT_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REFL];
    ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP]]);;

(* ------------------------------------------------------------------------- *)
(* Squares.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_SQUARE_FLIP = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    f g h i.
        rh_birth_square S Tv U V f g h i ==> rh_birth_square S U Tv V g f i h`,
  REWRITE_TAC[rh_birth_square] THEN ASM_SMT_TAC[]);;

let RH_BIRTH_SQUARE_INJ = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    f g h i x y.
        rh_birth_square S Tv U V f g h i /\
        x IN rh_view_carrier V /\ y IN rh_view_carrier V /\
        h x = h y /\ i x = i y
        ==> x = y`,
  REWRITE_TAC[rh_birth_square] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_rel (rh_view_center (V:(real^2)view)) (vec 0) x y`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RH_VIEW_REFL; RH_VIEW_REL_CENTER;
     rh_birth_hom];
    SIMP_TAC[RH_VIEW_REL_CENTER]]);;

let RH_BIRTH_SQUARE_SURJ = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    f g h i.
        rh_birth_square S Tv U V f g h i /\
        (!y. y IN rh_view_carrier S ==> ?x. x IN rh_view_carrier Tv /\ f x = y)
        ==> !y. y IN rh_view_carrier U
                ==> ?x. x IN rh_view_carrier V /\ i x = y`,
  REWRITE_TAC[rh_birth_square] THEN ASM_SMT_TAC[rh_birth_hom]);;

let RH_BIRTH_SQUARE_PASTE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    (T2:(real^2)view) (V2:(real^2)view) f g h i f' h' i'.
        rh_birth_square S Tv U V f g h i /\
        rh_birth_square Tv T2 V V2 f' h h' i'
        ==> rh_birth_square S T2 U V2 (f o f') g h' (i o i')`,
  ASM_SMT_TAC[rh_birth_square; RH_BIRTH_HOM_TRANS; o_THM; rh_birth_hom;
    RH_BIRTH_HOM_REL]);;

let RH_BIRTH_SQUARE_ID = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f.
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f
        ==> rh_birth_square S Tv S Tv f I I f`,
  ASM_SMT_TAC[rh_birth_square; RH_BIRTH_HOM_ID; I_THM]);;

let RH_BIRTH_SQUARE_PRICE_EQ = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    (V':(real^2)view) f g h i h' i' (k:K ring) P.
        rh_birth_square S Tv U V f g h i /\
        rh_birth_square S Tv U V' f g h' i' /\
        rh_cold_price k P
        ==> rh_price_center k P V = rh_price_center k P V'`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_birth_square] (ASSUME
    `rh_birth_square (S:(real^2)view) Tv U V f g h i`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_birth_square] (ASSUME
    `rh_birth_square (S:(real^2)view) Tv U V' f g h' i'`)) THEN
  SUBGOAL_THEN
   `?emb:idx->idx.
      !x. x IN rh_view_carrier (V':(real^2)view)
          ==> emb x IN rh_view_carrier (V:(real^2)view) /\
              (h:idx->idx) (emb x) = h' x /\ (i:idx->idx) (emb x) = i' x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[rh_birth_hom];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BIRTH_HOM_PRICE_EQ THEN EXISTS_TAC `emb:idx->idx` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP] THEN
    ASM_SMT_TAC[RH_VIEW_REL_IN; RH_VIEW_REL_CENTER; RH_BIRTH_HOM_REL];
    ASM_SMT_TAC[rh_birth_hom; RH_BIRTH_SQUARE_INJ];
    ASM_SMT_TAC[RH_BIRTH_HOM_REL]]);;

let RH_BIRTH_SQUARE_IXPAIR_EQ = prove
 (`!z w. (?a b. z = ixpair a b) /\ (?a b. w = ixpair a b) /\
         ixfst z = ixfst w /\ ixsnd z = ixsnd w
         ==> z = w`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;
let RH_BIRTH_SQUARE_PULLBACK_LEMMA = prove
 (`!(Tv:(real^2)view) (U:(real^2)view) (f:idx->idx) g E.
        E = {z | ?x y. x IN rh_view_carrier Tv /\ y IN rh_view_carrier U /\
                       f x = g y /\ z = ixpair x y}
        ==> rh_view_carrier
              (rh_view_sup (rh_view_comap E (rh_view_center Tv) ixfst)
                           (rh_view_comap E (rh_view_center U) ixsnd)) = E /\
            !s z w. rh_view_rel
                      (rh_view_sup (rh_view_comap E (rh_view_center Tv) ixfst)
                                   (rh_view_comap E (rh_view_center U) ixsnd))
                      s z w <=>
                    z IN E /\ w IN E /\
                    rh_view_rel (rh_view_center Tv) s (ixfst z) (ixfst w) /\
                    rh_view_rel (rh_view_center U) s (ixsnd z) (ixsnd w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER] THEN
  CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `z:idx` THEN
  EQ_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR]);;

let RH_BIRTH_SQUARE_EXISTS_OF_SURJECTIVE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) f g.
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_state U /\
        rh_birth_hom S Tv f /\ rh_birth_hom S U g /\
        (!y. y IN rh_view_carrier S ==> ?x. x IN rh_view_carrier Tv /\ f x = y)
        ==> ?V h i. rh_birth_square S Tv U V f g h i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x0 y0. x0 IN rh_view_carrier (Tv:(real^2)view) /\
                        y0 IN rh_view_carrier (U:(real^2)view) /\
                        (f:idx->idx) x0 = g y0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_state; rh_birth_hom];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_view_carrier (Tv:(real^2)view)) /\
                FINITE (rh_view_carrier (U:(real^2)view))` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[rh_birth_state]; ALL_TAC] THEN
  ABBREV_TAC `P = {z | ?x y. x IN rh_view_carrier (Tv:(real^2)view) /\
                             y IN rh_view_carrier (U:(real^2)view) /\
                             (f:idx->idx) x = g y /\ z = ixpair x y}` THEN
  POP_ASSUM(LABEL_TAC "P") THEN
  MP_TAC(ISPECL [`Tv:(real^2)view`; `U:(real^2)view`; `f:idx->idx`;
                 `g:idx->idx`; `P:idx->bool`]
                RH_BIRTH_SQUARE_PULLBACK_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_sup (rh_view_comap P (rh_view_center (Tv:(real^2)view)) ixfst)
                 (rh_view_comap P (rh_view_center (U:(real^2)view)) ixsnd)`;
    `\z:idx. if z IN P then ixfst z else x0`;
    `\z:idx. if z IN P then ixsnd z else y0`] THEN
  ASM_REWRITE_TAC[rh_birth_square] THEN
  REWRITE_TAC[rh_birth_state; rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP;
              RH_VIEW_REL_CENTER] THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "P" (SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ixprod (rh_view_carrier (Tv:(real^2)view))
                       (rh_view_carrier (U:(real^2)view))` THEN
    ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IN_IXPROD];
    ASM_SMT_TAC[MEMBER_NOT_EMPTY];
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR];
    SIMP_TAC[RH_VIEW_REL_CENTER];
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR];
    SIMP_TAC[RH_VIEW_REL_CENTER];
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `ixpair x y` THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ASM_SMT_TAC[RH_VIEW_REL_CENTER; RH_BIRTH_SQUARE_IXPAIR_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Nominal increments and births.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_NOMINAL_OF_EXISTS = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f b e (kty:K->bool) (lty:L->bool).
        (!U g. rh_birth_state U /\ rh_birth_hom S U g
               ==> ?V j i. rh_birth_square S Tv U V f g j i /\
                           rh_birth_increment U V b e kty /\
                           rh_birth_increment U V b e lty)
        ==> rh_birth_nominal S Tv f b e kty lty`,
  ASM_SMT_TAC[rh_birth_nominal; rh_birth_square; rh_birth_increment;
    RH_BIRTH_SQUARE_PRICE_EQ]);;

let RH_BIRTH_NOMINAL_INTERVAL = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f b e (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        rh_birth_nominal S Tv f b e kty lty
        ==> rh_birth_increment S Tv b e kty /\ rh_birth_increment S Tv b e lty`,
  ASM_SMT_TAC[rh_birth_nominal; RH_BIRTH_SQUARE_ID]);;

let RH_BIRTH_BORN_REFL = prove
 (`!(S:(real^2)view) (kty:K->bool) (lty:L->bool).
        rh_birth_state S ==> rh_birth_born S S I (&0) kty lty`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_birth_born; RH_BIRTH_HOM_ID; I_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `&0` THEN MATCH_MP_TAC RH_BIRTH_NOMINAL_OF_EXISTS THEN
  ASM_SMT_TAC[rh_birth_increment; IN_REAL_INTERVAL; RH_BIRTH_SQUARE_FLIP;
    RH_BIRTH_SQUARE_ID]);;

let RH_BIRTH_BORN_MONO = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) f e d (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty /\ e <= d
        ==> rh_birth_born S Tv f d kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_born] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:real` THEN
  UNDISCH_TAC `rh_birth_nominal (S:(real^2)view) Tv f b e (kty:K->bool)
                 (lty:L->bool)` THEN
  REWRITE_TAC[rh_birth_nominal; rh_birth_increment; IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[]);;

let RH_BIRTH_INCREMENT_ADD = prove
 (`!(U:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) b e c d (kty:K->bool).
        rh_birth_increment U Tv b e kty /\ rh_birth_increment Tv V c d kty
        ==> rh_birth_increment U V (b + c) (e + d) kty`,
  REWRITE_TAC[rh_birth_increment; IN_REAL_INTERVAL] THEN ASM_SMT_TAC[]);;

let RH_BIRTH_BORN_TRANS = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) f g e d
    (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty /\ rh_birth_born Tv U g d kty lty
        ==> rh_birth_born S U (f o g) (e + d) kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_born] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c:real` o
    check (fun th -> is_exists (concl th) &&
                     free_in `(g:idx->idx)` (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:real`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RH_BIRTH_HOM_TRANS];
    ASM_SMT_TAC[o_THM];
    EXISTS_TAC `b + c:real` THEN MATCH_MP_TAC RH_BIRTH_NOMINAL_OF_EXISTS THEN
    MAP_EVERY X_GEN_TAC [`U':(real^2)view`; `i:idx->idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:(real^2)view`; `Tv:(real^2)view`; `U':(real^2)view`;
                   `f:idx->idx`; `i:idx->idx`]
                  RH_BIRTH_SQUARE_EXISTS_OF_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `T':(real^2)view` (X_CHOOSE_THEN `h:idx->idx`
      (X_CHOOSE_THEN `j:idx->idx` ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`Tv:(real^2)view`; `U:(real^2)view`; `T':(real^2)view`;
                   `g:idx->idx`; `h:idx->idx`]
                  RH_BIRTH_SQUARE_EXISTS_OF_SURJECTIVE) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[rh_birth_square]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `U'':(real^2)view` (X_CHOOSE_THEN `h2:idx->idx`
      (X_CHOOSE_THEN `j2:idx->idx` ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`U'':(real^2)view`; `h2:idx->idx`;
                          `(j:idx->idx) o (j2:idx->idx)`] THEN
    ASM_SMT_TAC[RH_BIRTH_SQUARE_PASTE; rh_birth_nominal; RH_BIRTH_INCREMENT_ADD]]);;

let RH_BIRTH_NOMINAL_PUSH = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    f g h i b e (kty:K->bool) (lty:L->bool).
        rh_birth_nominal S Tv f b e kty lty /\ rh_birth_square S Tv U V f g h i
        ==> rh_birth_nominal U V i b e kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_nominal] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[RH_BIRTH_SQUARE_FLIP; RH_BIRTH_SQUARE_PASTE]);;

let RH_BIRTH_BORN_PUSH = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) (V:(real^2)view)
    f g h i e (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty /\ rh_birth_square S Tv U V f g h i
        ==> rh_birth_born U V i e kty lty`,
  ASM_SMT_TAC[rh_birth_born; rh_birth_square; RH_BIRTH_SQUARE_SURJ;
    RH_BIRTH_NOMINAL_PUSH]);;
