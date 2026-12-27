(* ------------------------------------------------------------------------- *)
(* Port maps: multigraphs whose vertices carry four ports, given by an       *)
(* involution on darts (vertex, port) whose fixed points are stubs; local    *)
(* environments of vertices; reachability and connectivity; induced and      *)
(* renamed maps.                                                             *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The vertices are a set V of a HOL type A. Ports are the numbers below   *)
(*   4 (tr_tensor_diagonal_port), darts are pairs (v,p) of type A#num,       *)
(*   tr_tensor_diagonal_dart V is the set V CROSS tr_tensor_diagonal_port.   *)
(* - A map is its flip function G : A#num->A#num, with the validity          *)
(*   predicate tr_tensor_diagonal_map V G (darts go to darts, involution on  *)
(*   the darts). Values of G off the darts are irrelevant.                   *)
(* - An environment (self and neighbours) is a pair (a,n) with               *)
(*   n : num->A#num, canonical (ARB) outside the ports:                      *)
(*   tr_tensor_diagonal_env X is the set of environments over X              *)
(*   (membership by components: TR_TENSOR_DIAGONAL_ENV_EQUIV).               *)
(* - Reachability, tr_tensor_diagonal_map_reach, is an inductive relation    *)
(*   (reflexive transitive closure of tr_tensor_diagonal_map_adj); lemmas    *)
(*   that follow paths take tr_tensor_diagonal_map V G and a start vertex    *)
(*   in V.                                                                   *)
(* - tr_tensor_diagonal_map_induce G p is the flip on the vertices of V      *)
(*   satisfying p (a subset). tr_tensor_diagonal_map_rename takes the        *)
(*   bijection e with its inverse e' (tr_tensor_diagonal_equiv V W e e').    *)
(*   The tagged union of a family of sets is tr_tensor_diagonal_sigma Ix V.  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 48 of the 50 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_port = new_definition
 `tr_tensor_diagonal_port = {p:num | p < 4}`;;

let tr_tensor_diagonal_dart = new_definition
 `tr_tensor_diagonal_dart (V:A->bool) = V CROSS tr_tensor_diagonal_port`;;

let tr_tensor_diagonal_on_dart = new_definition
 `tr_tensor_diagonal_on_dart (f:A->B) (d:A#num) = (f (FST d), SND d)`;;

let tr_tensor_diagonal_equiv = new_definition
 `tr_tensor_diagonal_equiv (V:A->bool) (W:B->bool) (e:A->B) (e':B->A) <=>
    (!x. x IN V ==> e x IN W /\ e' (e x) = x) /\
    (!y. y IN W ==> e' y IN V /\ e (e' y) = y)`;;

let tr_tensor_diagonal_swap = new_definition
 `tr_tensor_diagonal_swap (k:A#B) = (SND k,FST k)`;;

(* The tagged union of a family of sets.                                     *)

let tr_tensor_diagonal_sigma = new_definition
 `tr_tensor_diagonal_sigma (Ix:K->bool) (V:K->A->bool) = {(i,v) | i IN Ix /\ v IN V i}`;;

let tr_tensor_diagonal_map = new_definition
 `tr_tensor_diagonal_map (V:A->bool) (G:A#num->A#num) <=>
    !d. d IN tr_tensor_diagonal_dart V ==> G d IN tr_tensor_diagonal_dart V /\ G (G d) = d`;;

(* ------------------------------------------------------------------------- *)
(* Local environments.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_env = new_definition
 `tr_tensor_diagonal_env (X:A->bool) = X CROSS cartesian_product tr_tensor_diagonal_port (\i. tr_tensor_diagonal_dart X)`;;

let tr_tensor_diagonal_env_map = new_definition
 `tr_tensor_diagonal_env_map (f:A->B) (e:A#(num->A#num)) =
    (f (FST e), RESTRICTION tr_tensor_diagonal_port (\i. tr_tensor_diagonal_on_dart f (SND e i)))`;;

let TR_TENSOR_DIAGONAL_ENV_SELF_MAP = prove
 (`!(f:A->B) e. FST (tr_tensor_diagonal_env_map f e) = f (FST e)`,
  REWRITE_TAC[tr_tensor_diagonal_env_map]);;

let TR_TENSOR_DIAGONAL_ENV_NBR_MAP = prove
 (`!(f:A->B) e i.
     i < 4 ==> SND (tr_tensor_diagonal_env_map f e) i = (f (FST (SND e i)), SND (SND e i))`,
  SIMP_TAC[tr_tensor_diagonal_env_map; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM;
           tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_ENV_EQUIV = prove
 (`!(X:A->bool) e.
     e IN tr_tensor_diagonal_env X <=>
     FST e IN X /\ SND e IN cartesian_product tr_tensor_diagonal_port (\i. tr_tensor_diagonal_dart X)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_env; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_MAP_CP_INSERT = prove
 (`!(a:A) k (s:A->B->bool).
     ~(a IN k)
     ==> cartesian_product (a INSERT k) s =
         IMAGE (\(x,g). \i. if i = a then x else g i) (s a CROSS cartesian_product k s) /\
         (!x y. x IN s a CROSS cartesian_product k s /\ y IN s a CROSS cartesian_product k s /\
                (\(x,g). \i. if i = a then x else g i) x = (\(x,g). \i. if i = a then x else g i) y
                ==> x = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM; IN_INSERT] THEN
    X_GEN_TAC `h:A->B` THEN EQ_TAC THENL
     [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`(h:A->B) a`; `RESTRICTION (k:A->bool) (h:A->B)`] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[]];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
                PAIR_EQ; FUN_EQ_THM] THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_MAP_CARD_CP = prove
 (`!(k:A->bool) (s:A->B->bool).
     FINITE k /\ (!i. i IN k ==> FINITE (s i))
     ==> CARD (cartesian_product k s) = nproduct k (\i. CARD (s i))`,
  MATCH_ACCEPT_TAC CARD_CARTESIAN_PRODUCT);;

let TR_TENSOR_DIAGONAL_MAP_IN_DART = prove
 (`!(V:A->bool) d. d IN tr_tensor_diagonal_dart V <=> FST d IN V /\ SND d < 4`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_dart; IN_CROSS; tr_tensor_diagonal_port;
              IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_ENV_CARD = prove
 (`!X:A->bool. FINITE X ==> CARD (tr_tensor_diagonal_env X) = CARD X * (CARD X * 4) EXP 4`,
  ASM_SIMP_TAC[tr_tensor_diagonal_port; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
               tr_tensor_diagonal_dart; FINITE_CROSS; CARD_CROSS; tr_tensor_diagonal_env;
               FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_MAP_CARD_CP; NPRODUCT_CONST]);;

let TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP = prove
 (`!(V:A->bool) G d. tr_tensor_diagonal_map V G /\ d IN tr_tensor_diagonal_dart V ==> G (G d) = d`,
  MESON_TAC[tr_tensor_diagonal_map]);;

let tr_tensor_diagonal_map_env = new_definition
 `tr_tensor_diagonal_map_env (G:A#num->A#num) (L:A->B) v =
    (L v, RESTRICTION tr_tensor_diagonal_port (\i. tr_tensor_diagonal_on_dart L (G (v,i))))`;;

let TR_TENSOR_DIAGONAL_MAP_ENV_SELF = prove
 (`!(G:A#num->A#num) (L:A->B) v. FST (tr_tensor_diagonal_map_env G L v) = L v`,
  REWRITE_TAC[tr_tensor_diagonal_map_env]);;

let TR_TENSOR_DIAGONAL_MAP_ENV_NBR = prove
 (`!(G:A#num->A#num) (L:A->B) v i.
     i < 4 ==> SND (tr_tensor_diagonal_map_env G L v) i = (L (FST (G (v,i))), SND (G (v,i)))`,
  SIMP_TAC[tr_tensor_diagonal_map_env; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM;
           tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_MAP_ENV_MAP = prove
 (`!(G:A#num->A#num) (L:A->B) (f:B->C) v.
     tr_tensor_diagonal_env_map f (tr_tensor_diagonal_map_env G L v) = tr_tensor_diagonal_map_env G (\v. f (L v)) v`,
  ASM_SMT_TAC[tr_tensor_diagonal_env_map; tr_tensor_diagonal_map_env; PAIR_EQ; FUN_EQ_THM;
    RESTRICTION; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_MAP_ENV_IN = prove
 (`!(V:A->bool) G (L:A->B) X v.
     tr_tensor_diagonal_map V G /\ v IN V /\ (!u. u IN V ==> L u IN X)
     ==> tr_tensor_diagonal_map_env G L v IN tr_tensor_diagonal_env X`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_env; tr_tensor_diagonal_env; IN_CROSS;
              RESTRICTION_IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_map;
              tr_tensor_diagonal_dart; tr_tensor_diagonal_on_dart]);;

(* ------------------------------------------------------------------------- *)
(* Adjacency, reachability, connectivity.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_adj = new_definition
 `tr_tensor_diagonal_map_adj (G:A#num->A#num) x y <=> ?i. i < 4 /\ FST (G (x,i)) = y`;;

let TR_TENSOR_DIAGONAL_MAP_REACH_RULES,TR_TENSOR_DIAGONAL_MAP_REACH_INDUCTION,TR_TENSOR_DIAGONAL_MAP_REACH_CASES =
  new_inductive_definition
 `(!x. tr_tensor_diagonal_map_reach (G:A#num->A#num) x x) /\
  (!x y z. tr_tensor_diagonal_map_reach G x y /\ tr_tensor_diagonal_map_adj G y z ==> tr_tensor_diagonal_map_reach G x z)`;;

let tr_tensor_diagonal_map_preconn = new_definition
 `tr_tensor_diagonal_map_preconn (V:A->bool) (G:A#num->A#num) <=>
    !x y. x IN V /\ y IN V ==> tr_tensor_diagonal_map_reach G x y`;;

let TR_TENSOR_DIAGONAL_MAP_FLIP_IN = prove
 (`!(V:A->bool) G v i.
     tr_tensor_diagonal_map V G /\ v IN V /\ i < 4
     ==> FST (G (v,i)) IN V /\ SND (G (v,i)) < 4`,
  SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_MAP_ADJ_FLIP = prove
 (`!(G:A#num->A#num) d. SND d < 4 ==> tr_tensor_diagonal_map_adj G (FST d) (FST (G d))`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_map_adj] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_ADJ_REACH = prove
 (`!(G:A#num->A#num) x y. tr_tensor_diagonal_map_adj G x y ==> tr_tensor_diagonal_map_reach G x y`,
  MESON_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_RULES]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_FLIP = prove
 (`!(G:A#num->A#num) d. SND d < 4 ==> tr_tensor_diagonal_map_reach G (FST d) (FST (G d))`,
  MESON_TAC[TR_TENSOR_DIAGONAL_MAP_ADJ_FLIP; TR_TENSOR_DIAGONAL_MAP_ADJ_REACH]);;

let TR_TENSOR_DIAGONAL_MAP_ADJ_SYMM = prove
 (`!(V:A->bool) G x y.
     tr_tensor_diagonal_map V G /\ x IN V /\ tr_tensor_diagonal_map_adj G x y ==> tr_tensor_diagonal_map_adj G y x`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_adj; tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_REFL = prove
 (`!(G:A#num->A#num) x. tr_tensor_diagonal_map_reach G x x`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_RULES]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_TRANS = prove
 (`!(G:A#num->A#num) x y z.
     tr_tensor_diagonal_map_reach G x y /\ tr_tensor_diagonal_map_reach G y z ==> tr_tensor_diagonal_map_reach G x z`,
  GEN_TAC THEN
  SUBGOAL_THEN `!y z. tr_tensor_diagonal_map_reach (G:A#num->A#num) y z
                      ==> !x. tr_tensor_diagonal_map_reach G x y ==> tr_tensor_diagonal_map_reach G x z`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_INDUCTION THEN
  MESON_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_RULES]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT = prove
 (`!(G:A#num->A#num) x y P.
     tr_tensor_diagonal_map_reach G x y /\ P x /\
     (!v i. i < 4 /\ P v ==> P (FST (G (v,i))))
     ==> P y`,
  GEN_TAC THEN
  SUBGOAL_THEN `!x y. tr_tensor_diagonal_map_reach (G:A#num->A#num) x y
                      ==> !P. P x /\ (!v i. i < 4 /\ P v ==> P (FST (G (v,i)))) ==> P y`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_INDUCTION THEN
  REWRITE_TAC[tr_tensor_diagonal_map_adj] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_SYMM = prove
 (`!(V:A->bool) G x y.
     tr_tensor_diagonal_map V G /\ x IN V /\ tr_tensor_diagonal_map_reach G x y ==> tr_tensor_diagonal_map_reach G y x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A#num->A#num`; `x:A`; `y:A`;
                 `\v:A. v IN V /\ tr_tensor_diagonal_map_reach G v x`] TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    TR_TENSOR_DIAGONAL_MAP_REACH_TRANS; TR_TENSOR_DIAGONAL_MAP_ADJ_REACH;
    TR_TENSOR_DIAGONAL_MAP_ADJ_SYMM; tr_tensor_diagonal_map_adj]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_MAP = prove
 (`!(V:A->bool) G (H:B#num->B#num) (f:A->B) x y.
     tr_tensor_diagonal_map V G /\ x IN V /\ tr_tensor_diagonal_map_reach G x y /\
     (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_reach H (f (FST d)) (f (FST (G d))))
     ==> tr_tensor_diagonal_map_reach H (f x) (f y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A#num->A#num`; `x:A`; `y:A`;
                 `\v:A. v IN V /\ tr_tensor_diagonal_map_reach (H:B#num->B#num) (f x) (f v)`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    TR_TENSOR_DIAGONAL_MAP_REACH_TRANS; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_MAP_REACH_CONST = prove
 (`!(V:A->bool) G (f:A->B) x y.
     tr_tensor_diagonal_map V G /\ x IN V /\ tr_tensor_diagonal_map_reach G x y /\
     (!d. d IN tr_tensor_diagonal_dart V ==> f (FST d) = f (FST (G d)))
     ==> f x = f y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A#num->A#num`; `x:A`; `y:A`;
                 `\v:A. v IN V /\ (f:A->B) x = f v`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

(* ------------------------------------------------------------------------- *)
(* Induced maps, partitions into connected parts, renaming.                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_induce = new_definition
 `tr_tensor_diagonal_map_induce (G:A#num->A#num) (p:A->bool) d =
    if p (FST (G d)) then G d else d`;;

let TR_TENSOR_DIAGONAL_MAP_INDUCE = prove
 (`!(V:A->bool) G p.
     tr_tensor_diagonal_map V G ==> tr_tensor_diagonal_map {v | v IN V /\ p v} (tr_tensor_diagonal_map_induce G p)`,
  SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_induce]);;

let TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_POS = prove
 (`!(G:A#num->A#num) p d. p (FST (G d)) ==> tr_tensor_diagonal_map_induce G p d = G d`,
  SIMP_TAC[tr_tensor_diagonal_map_induce]);;

let TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_NEG = prove
 (`!(G:A#num->A#num) p d. ~p (FST (G d)) ==> tr_tensor_diagonal_map_induce G p d = d`,
  SIMP_TAC[tr_tensor_diagonal_map_induce]);;

let tr_tensor_diagonal_map_part = new_definition
 `tr_tensor_diagonal_map_part (V:A->bool) (G:A#num->A#num) (p:A->K) <=>
    !i. tr_tensor_diagonal_map_preconn {v | v IN V /\ p v = i} (tr_tensor_diagonal_map_induce G (\v. p v = i))`;;

let tr_tensor_diagonal_map_rename = new_definition
 `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->B) (e':B->A) d =
    tr_tensor_diagonal_on_dart e (G (e' (FST d), SND d))`;;

let TR_TENSOR_DIAGONAL_MAP_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' ==> tr_tensor_diagonal_map W (tr_tensor_diagonal_map_rename G e e')`,
  SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_equiv;
          tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY = prove
 (`!(V:A->bool) (W:B->bool) G e e' d.
     tr_tensor_diagonal_equiv V W e e' /\ FST d IN V
     ==> tr_tensor_diagonal_map_rename G e e' (e (FST d), SND d) = tr_tensor_diagonal_on_dart e (G d)`,
  SIMP_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_map_rename]);;

let TR_TENSOR_DIAGONAL_MAP_RENAME_ENV = prove
 (`!(V:A->bool) (W:B->bool) G e e' (L:B->C) v.
     tr_tensor_diagonal_equiv V W e e' /\ v IN V
     ==> tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename G e e') L (e v) = tr_tensor_diagonal_map_env G (L o e) v`,
  SIMP_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_map_env; tr_tensor_diagonal_map_rename;
           tr_tensor_diagonal_on_dart; o_THM]);;

let TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\ tr_tensor_diagonal_equiv V W e e'
     ==> tr_tensor_diagonal_map_preconn W (tr_tensor_diagonal_map_rename G e e')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->B) ((e':B->A) x) = x /\ e (e' y) = y /\ e' x IN V /\ e' y IN V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `x:B` o rand o concl)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_MAP THEN
  MAP_EVERY EXISTS_TAC [`V:A->bool`; `G:A#num->A#num`] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `d:A#num` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->B) e'`;
                 `((e:A->B) (FST (d:A#num)), SND d)`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY; tr_tensor_diagonal_on_dart]);;
