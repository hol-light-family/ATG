(* ========================================================================= *)
(* Finite reads: the calculus of validity (RH_COLD_PRICE_VALID_EQ_ZERO,      *)
(* _PULL, _READ); and the conventions for the finite read law and the        *)
(* read-knowledge rules, which stand in RH/rh_read_cost_bounds.ml and        *)
(* RH/rh_read_free_cost.ml.                                                  *)
(*                                                                           *)
(* The finite read law (price rules for finite reads: closed-form baseline,  *)
(* independence of the representing family, nonnegativity, the zero          *)
(* profile, a one-sided Lipschitz bound, convexity in the scale, fresh       *)
(* diagonals, independent factors, swapping two reads, and nonnegativity of  *)
(* reads in general contexts) has no predicate: its rules are the conjuncts  *)
(* of the theorem RH_FINITE_READ of RH/rh_read_cost_bounds.ml, and the       *)
(* conjuncts as theorems, monotonicity, the linear bound of read costs and   *)
(* RH_COLD_PRICE_VALID_MONO stand in that file too. The read-knowledge rules *)
(* (the finite read law and the rules of validity: copies and constants,     *)
(* reads, maps, sums, biadditive maps, maxima in Z/q^n) have no predicate    *)
(* either: they are theorems of RH/rh_read_free_cost.ml, and the theorem     *)
(* RH_COLD_PRICE_VALID_OF_READ and the rule RH_COLD_PRICE_VALID_NEG of the   *)
(* calculus stand at the end of that file.                                   *)
(*                                                                           *)
(*   RH_COLD_PRICE_VALID_EQ_ZERO, _PULL, _READ                               *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_cost.ml and RH/rh_label_read.ml).     *)
(* - The laws speak of all labels, groups and index sets. Labels are idx     *)
(*   sets and groups idx groups, so only the type of the field remains:      *)
(*   RH_FINITE_READ is polymorphic in the type A of the field, stating       *)
(*   every law for all cold prices over fields k:A ring. The index sets of   *)
(*   its conjuncts are finite nonempty sets J, K:num->bool (as in the        *)
(*   definition of rh_cold_price_read_cost); the theorems RH_COLD_PRICE_...  *)
(*   state the laws for index sets of any types B, C. A                      *)
(*   theorem that uses the finite read law has no hypothesis for it: its     *)
(*   proof cites RH_FINITE_READ or the theorems behind it. A theorem that    *)
(*   uses the read-knowledge rules has none either: its proof cites the      *)
(*   rules, theorems of RH/rh_read_free_cost.ml.                             *)
(* - Typing hypotheses (in every law): rh_cold_price k P (field k            *)
(*   included), abelian_group g and FINITE (group_carrier g), signals        *)
(*   mapping the carrier into the group, finite (nonempty) carriers of the   *)
(*   views, FINITE (s i) for the site sets, tensors with values in the       *)
(*   ring.                                                                   *)
(* - The logarithm of the order of the group is                              *)
(*   lib_rlog (&(CARD (group_carrier g))); the sum over the index set is     *)
(*   sum J; convexity is real_convex_on on the nonnegative reals; the        *)
(*   scaled profile is rh_profile_scale a f.                                 *)
(* - Fresh diagonals: the view is                                            *)
(*   rh_view_copies (group_carrier g) s (\e. e), the signal is \e. e.        *)
(* - The read-knowledge rules: a map of groups is m with                     *)
(*   group_homomorphism (g,h) m; a biadditive map is m:idx->idx->idx with    *)
(*   m a a homomorphism from h to l for a in g and \a. m a b a homomorphism  *)
(*   from g to l for b in h (as in the bilinear rule of                      *)
(*   RH/rh_read_certificates.ml); the sum and the negative of signals are    *)
(*   group_mul g and group_inv g, the difference is group_div g,             *)
(*   pointwise; Z/q^n is any idx group isomorphic to                         *)
(*   integer_mod_group (q EXP n), with prime q and ring_char k = q. Points   *)
(*   of the plane are z, z1, z2.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 14 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_read_cost.ml";;
needs "RH/rh_label_mask_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* RH_READ_FINITE_BASE_PAIR: rh_shares_base (ixpair a b) = a.                *)
(* ------------------------------------------------------------------------- *)

let RH_READ_FINITE_BASE_PAIR = prove
 (`!a b. rh_shares_base (ixpair a b) = a`,
  REWRITE_TAC[rh_shares_base; TR_BASIC_IXPAIR]);;

(* ------------------------------------------------------------------------- *)
(* The calculus of validity (rh_cold_price_valid).                           *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_VALID_EQ_ZERO = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_cold_price_valid k P g V x f
        ==> rh_cold_price_read_cost k P g V x f = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`V:(real^2)view`; `\e:idx. e`] o
    GEN_REWRITE_RULE I [rh_cold_price_valid]) THEN
  ASM_SIMP_TAC[ETA_AX; RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_IN]);;

let RH_COLD_PRICE_VALID_PULL = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) f (j:idx->idx).
        rh_cold_price_valid k P g V x f /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V j) (rh_view_center W)
        ==> rh_cold_price_valid k P g W (\e. x (j e)) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_valid] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`U:(real^2)view`; `i:idx->idx`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`U:(real^2)view`;
                                `\e. (j:idx->idx) ((i:idx->idx) e)`]) THEN
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER]);;

let RH_COLD_PRICE_VALID_READ = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view) (x:idx->idx)
    f (y:idx->idx) (J:B->bool) (t:B->real^2->bool).
        rh_cold_price_valid k P g V x f /\
        FINITE J /\ (!i. i IN J ==> FINITE (t i))
        ==> rh_cold_price_valid k P g (rh_view_read J h V y t)
              (\z. x (rh_shares_base z)) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_COLD_PRICE_VALID_PULL THEN
  ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_LE_TRANS; RH_VIEW_COMAP_LE_READ; RH_VIEW_LE_CENTER]);;
