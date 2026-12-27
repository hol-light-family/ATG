(* ========================================================================= *)
(* Exact identities for fresh reads. A read with a single share is a copy;   *)
(* its baseline is zero and its mask cost the increment of copying. The      *)
(* value of a profile (mass times log of the alphabet size) and the total    *)
(* diagonal value of a mask; the fresh cost of a mask (the mask cost of the  *)
(* identity signal on the bottom view of the alphabet) is the total value    *)
(* minus the baseline, a single fresh read costs the value of its span, and  *)
(* reading in the context of a fresh read (or of copies) costs the           *)
(* difference of fresh costs of the concatenated masks.                      *)
(*                                                                           *)
(*   rh_read_value G f                  the value of the profile f           *)
(*   rh_read_total G J s                the total diagonal value of a mask   *)
(*   rh_cold_price_fresh_cost k P J g s the fresh cost of a mask             *)
(*   RH_SHARES_PART_UNIT, RH_VIEW_CENTER_READ_SINGLE,                        *)
(*   RH_PRICE_CENTER_READ_SINGLE, RH_PRICE_BASELINE_SINGLE,                  *)
(*   RH_PRICE_MASK_COST_SINGLE, RH_READ_VALUE_ADD, _MODULAR, _SPAN,          *)
(*   RH_READ_TOTAL_SUM_ELIM, RH_COLD_PRICE_CENTER_COPIES_VALUE,              *)
(*   RH_COLD_PRICE_FRESH_COST_EQ, _SINGLE, RH_COLD_PRICE_MASK_COST_FRESH,    *)
(*   RH_COLD_PRICE_MASK_COST_COPIES                                          *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_read.ml, RH/rh_read_mask.ml and      *)
(* RH/rh_read_representation.ml).                                            *)
(* - A single share is the index set {a}, a:B of any type, with the constant *)
(*   family \i. s; the concatenation of one site set r with a family t is    *)
(*   rh_read_sum_elim (\i. r) t on IMAGE INL {a} UNION IMAGE INR K.          *)
(* - rh_read_value G f is defined for a set G of any type (the alphabet      *)
(*   size is CARD G; groups use G = group_carrier g); the logarithm is       *)
(*   lib_rlog. The total rh_read_total G J s is a sum over J (sum J).        *)
(* - RH_PRICE_CENTER_READ_SINGLE, RH_PRICE_BASELINE_SINGLE and               *)
(*   RH_PRICE_MASK_COST_SINGLE assume only a flex price                      *)
(*   (rh_flex_price k v P); the lemmas RH_COLD_PRICE_... assume              *)
(*   rh_cold_price k P.                                                      *)
(* - The alphabet as a set of labels is the carrier group_carrier g: the     *)
(*   copies are rh_view_copies (group_carrier g) s (\e. e) and the bottom    *)
(*   view is rh_view_bot (group_carrier g); the identity signal is \e. e     *)
(*   and the base of a label of a read is rh_shares_base.                    *)
(*   RH_COLD_PRICE_CENTER_COPIES_VALUE is for any finite set G of idx        *)
(*   labels.                                                                 *)
(* - The lemmas RH_READ_FRESH_... are internal (among them                   *)
(*   RH_READ_FRESH_CENTER_READ_FRESH and                                     *)
(*   RH_READ_FRESH_CENTER_READ_READ_FRESH, the central prices of a fresh     *)
(*   read and of a read after a fresh read).                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_label_mask_cost.ml";;
needs "RH/rh_label_read.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_read_mask.ml";;
needs "RH/rh_read_representation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A single share is a copy.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_SHARES_PART_UNIT = prove
 (`!(a:B) (g:idx group) E (x:idx->idx) z.
        z IN rh_shares {a} g E x
        ==> rh_shares_part {a} z a = x (rh_shares_base z)`,
  ASM_SMT_TAC[RH_SHARES_IN; FINITE_SING; IN_SING; GROUP_SUM_SING]);;

let RH_VIEW_CENTER_READ_SINGLE = prove
 (`!(a:B) (g:idx group) (V:(real^2)view) (x:idx->idx) (s:real^2->bool).
        FINITE s
        ==> rh_view_center (rh_view_read {a} g V x (\i. s)) =
            rh_view_center
              (rh_view_comap (rh_shares {a} g (rh_view_carrier V) x)
                 (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x))
                 rh_shares_base)`,
  ASM_SMT_TAC[RH_VIEW_CENTER_EXT; RH_VIEW_REL_READ; FINITE_SING;
    RH_VIEW_REL_COMAP; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; RH_SHARES_PART_UNIT;
      RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_PRICE_CENTER_READ_SINGLE = prove
 (`!(k:A ring) v (P:plane_price) (a:B)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:real^2->bool).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\ FINITE s
        ==> rh_price_center k P (rh_view_read {a} g V x (\i. s)) =
            rh_price_center k P
              (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_CENTER_CONGR THEN
  ASM_SMT_TAC[RH_VIEW_READ_FINITE; FINITE_SING; RH_VIEW_REL_READ; RH_VIEW_REL_SUP;
    RH_VIEW_REL_COPIES; RH_SHARES_BASE_SURJECTIVE; NOT_INSERT_EMPTY;
    RH_VIEW_CENTER_READ_SINGLE]);;

let RH_PRICE_BASELINE_SINGLE = prove
 (`!(k:A ring) v (P:plane_price) (a:B)
    (g:idx group) (s:real^2->bool).
        rh_flex_price k v P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE s
        ==> rh_price_baseline k P {a} g (\i. s) = &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_price_baseline;
    RH_PRICE_CENTER_READ_SINGLE; RH_VIEW_REL_BOT; FINITE_SING; GROUP_ID] THEN
  SUBGOAL_THEN
   `rh_view_sup (rh_view_bot {ixunit})
      (rh_view_copies {ixunit} s (\e:idx. group_id (g:idx group))) =
    (rh_view_bot {ixunit}:(real^2)view)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT;
                 RH_VIEW_REL_COPIES] THEN MESON_TAC[];
    ASM_SIMP_TAC[RH_PRICE_CENTER_BOT; FINITE_SING]]);;

let RH_PRICE_MASK_COST_SINGLE = prove
 (`!(k:A ring) v (P:plane_price) (a:B)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:real^2->bool).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\ FINITE s
        ==> rh_price_mask_cost k P {a} g V x (\i. s) =
            rh_price_center k P
              (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x)) -
            rh_price_center k P V`,
  ASM_SMT_TAC[rh_price_mask_cost; RH_PRICE_CENTER_READ_SINGLE;
    RH_PRICE_BASELINE_SINGLE]);;

(* ------------------------------------------------------------------------- *)
(* Values.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_read_value = new_definition
 `rh_read_value (G:A->bool) (f:rh_profile) =
    lib_rlog (&(CARD G)) * rh_profile_mass f`;;

let RH_READ_VALUE_ADD = prove
 (`!(G:A->bool) f f'.
        rh_read_value G (rh_profile_add f f') =
        rh_read_value G f + rh_read_value G f'`,
  REWRITE_TAC[rh_read_value; RH_PROFILE_MASS_ADD] THEN REAL_ARITH_TAC);;

let RH_READ_VALUE_MODULAR = prove
 (`!(G:A->bool) f f'.
        rh_read_value G (rh_profile_sup f f') +
        rh_read_value G (rh_profile_inf f f') =
        rh_read_value G f + rh_read_value G f'`,
  REWRITE_TAC[rh_read_value; GSYM REAL_ADD_LDISTRIB;
              RH_PROFILE_MASS_SUP_ADD_MASS_INF]);;

let RH_READ_VALUE_SPAN = prove
 (`!(G:A->bool) (s:real^2->bool).
        FINITE s
        ==> rh_read_value G (rh_profile_span s) =
            rh_cell_width (rh_cell_hull s) * lib_rlog (&(CARD G))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_read_value; rh_profile_mass; rh_profile_span;
    RH_CELL_WIDTH_EQ_ANGULAR; RH_CELL_HULL] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RH_CELL_PROFILE_APPLY; RH_CELL_HULL]);;

let rh_read_total = new_definition
 `rh_read_total (G:A->bool) (J:B->bool) (s:B->real^2->bool) =
    sum J (\i. rh_read_value G (rh_profile_span (s i)))`;;

let RH_READ_TOTAL_SUM_ELIM = prove
 (`!(G:A->bool) (J:B->bool) (K:C->bool) (s:B->real^2->bool)
    (t:C->real^2->bool).
        FINITE J /\ FINITE K
        ==> rh_read_total G (IMAGE INL J UNION IMAGE INR K)
              (rh_read_sum_elim s t) =
            rh_read_total G J s + rh_read_total G K t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_read_total] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUM_IMAGE; sum_INJECTIVE; o_DEF; rh_read_sum_elim]);;

(* ------------------------------------------------------------------------- *)
(* Fresh reads.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_fresh_cost = new_definition
 `rh_cold_price_fresh_cost (k:A ring)
                           (P:plane_price)
                           (J:B->bool) (g:idx group) (s:B->real^2->bool) =
    rh_price_mask_cost k P J g (rh_view_bot (group_carrier g)) (\e. e) s`;;

let RH_COLD_PRICE_CENTER_COPIES_VALUE = prove
 (`!(k:A ring) (P:plane_price) G
    (s:real^2->bool).
        rh_cold_price k P /\ FINITE G /\ FINITE s
        ==> rh_price_center k P (rh_view_copies G s (\e. e)) =
            rh_read_value G (rh_profile_span s)`,
  ASM_SMT_TAC[RH_PRICE_CENTER_COPIES; RH_COLD_PRICE_PRICE; RH_READ_VALUE_SPAN;
    RH_CELL_WIDTH_HULL]);;

let RH_READ_FRESH_CENTER_READ_FRESH = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_center k P
              (rh_view_read J g (rh_view_bot (group_carrier g)) (\e. e) s) =
            rh_read_total (group_carrier g) J s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  TRANS_TAC EQ_TRANS
   `rh_price_center (k:A ring) P
      (rh_view_pi (J:B->bool)
         (\i. rh_view_copies (group_carrier g) ((s:B->real^2->bool) i)
                (\e. e)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_CENTER_CONGR THEN
    MAP_EVERY EXISTS_TAC [`rh_triv_av (k:A ring)`; `ixsnd`] THEN
    ASM_SIMP_TAC[RH_VIEW_READ_FINITE; RH_VIEW_REL_BOT; RH_VIEW_REL_READ;
      RH_VIEW_REL_PI] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `w:idx` THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[RH_SHARES_IN; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IN_IXPI;
          RH_VIEW_REL_COPIES];
        DISCH_TAC THEN
        EXISTS_TAC `ixpair (group_sum (g:idx group) (J:B->bool) (ixapp J w))
                      (ixfun J (ixapp J w))` THEN
        ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IXAPP] THEN
        REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
        ASM_SMT_TAC[GROUP_SUM; TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IXFUN_IXAPP;
          RH_VIEW_REL_COPIES]];
      ASM_SMT_TAC[RH_SHARES_IN; rh_shares_part; TR_BASIC_IXPAIR;
        TR_BASIC_IXFUN_IN_IXPI; RH_VIEW_CENTER_EXT; RH_VIEW_REL_COMAP;
        RH_VIEW_REL_READ; RH_VIEW_REL_PI; RH_VIEW_REL_COPIES; RH_VIEW_REL_BOT]];
    MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                   `P:plane_price`; `J:B->bool`;
                   `\i. rh_view_copies (group_carrier (g:idx group))
                          ((s:B->real^2->bool) i) (\e:idx. e)`]
      RH_PRICE_CENTER_PI) THEN
    ASM_SMT_TAC[RH_VIEW_REL_COPIES; GROUP_ID; rh_read_total;
      SUM_EQ; RH_COLD_PRICE_CENTER_COPIES_VALUE]]);;

let RH_COLD_PRICE_FRESH_COST_EQ = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_fresh_cost k P J g s =
            rh_read_total (group_carrier g) J s - rh_price_baseline k P J g s`,
  ASM_SMT_TAC[RH_COLD_PRICE_PRICE; rh_cold_price_fresh_cost; rh_price_mask_cost;
    RH_READ_FRESH_CENTER_READ_FRESH; RH_PRICE_CENTER_BOT]);;

let RH_COLD_PRICE_FRESH_COST_SINGLE = prove
 (`!(k:A ring) (P:plane_price) (a:B)
    (g:idx group) (s:real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE s
        ==> rh_cold_price_fresh_cost k P {a} g (\i. s) =
            rh_read_value (group_carrier g) (rh_profile_span s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_SIMP_TAC[rh_cold_price_fresh_cost; RH_PRICE_MASK_COST_SINGLE;
    RH_VIEW_REL_BOT] THEN
  SUBGOAL_THEN
   `rh_view_sup (rh_view_bot (group_carrier (g:idx group)))
      (rh_view_copies (group_carrier g) s (\e:idx. e)) =
    (rh_view_copies (group_carrier g) s (\e:idx. e):(real^2)view)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT;
                 RH_VIEW_REL_COPIES] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_BOT; RH_COLD_PRICE_CENTER_COPIES_VALUE]);;

let RH_READ_FRESH_GROUP_SUM_SUM = prove
 (`!(g:idx group) (J:B->bool) (K:C->bool) (f:B+C->idx).
        abelian_group g /\ FINITE J /\ FINITE K /\
        (!i. i IN J ==> f (INL i) IN group_carrier g)
        ==> group_sum g (IMAGE INL J UNION IMAGE INR K) f =
            group_mul g (group_sum g J (\i. f (INL i)))
                        (group_sum g K (\j. f (INR j)))`,
  ASM_SMT_TAC[ABELIAN_GROUP_SUM_UNION; FINITE_IMAGE; DISJOINT;
    IN_IMAGE; GROUP_SUM_IMAGE;
    o_DEF]);;

let RH_READ_FRESH_BASE_PAIR = prove
 (`!a b. rh_shares_base (ixpair a b) = a`,
  REWRITE_TAC[rh_shares_base; TR_BASIC_IXPAIR]);;

let RH_READ_FRESH_PART_PAIR = prove
 (`!(J:B->bool) a f i.
        FINITE J /\ i IN J ==> rh_shares_part J (ixpair a (ixfun J f)) i = f i`,
  SIMP_TAC[rh_shares_part; TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

let RH_READ_FRESH_CENTER_READ_READ_FRESH = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_price_center k P
              (rh_view_read K g
                 (rh_view_read J g (rh_view_bot (group_carrier g)) (\e. e) s)
                 rh_shares_base t) =
            rh_price_baseline k P (IMAGE INL J UNION IMAGE INR K) g
              (rh_read_sum_elim s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `FINITE (IMAGE INL (J:B->bool) UNION IMAGE INR (K:C->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN IMAGE INL (J:B->bool) UNION IMAGE INR (K:C->bool)
        ==> FINITE (rh_read_sum_elim (s:B->real^2->bool)
                      (t:C->real^2->bool) c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; rh_read_sum_elim];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\e:idx. e)
        ==> rh_shares_base z IN group_carrier g /\
            (!i. i IN J ==> rh_shares_part J z i IN group_carrier g) /\
            group_sum g J (rh_shares_part J z) = rh_shares_base z`
  (LABEL_TAC "mJ") THENL
   [ASM_SMT_TAC[RH_SHARES_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN rh_shares (K:C->bool) (g:idx group)
               (rh_shares (J:B->bool) g (group_carrier g) (\e:idx. e))
               rh_shares_base
        ==> rh_shares_base w IN
              rh_shares J g (group_carrier g) (\e:idx. e) /\
            (!j. j IN K ==> rh_shares_part K w j IN group_carrier g) /\
            group_sum g K (rh_shares_part K w) =
            rh_shares_base (rh_shares_base w)`
  (LABEL_TAC "mK") THENL
   [ASM_SMT_TAC[RH_SHARES_IN];
    ALL_TAC] THEN
  ABBREV_TAC
   `joinw = \w. ixpair ixunit
                (ixfun (IMAGE INL (J:B->bool) UNION IMAGE INR (K:C->bool))
                   (rh_read_sum_elim (rh_shares_part J (rh_shares_base w))
                      (\j. group_inv (g:idx group) (rh_shares_part K w j))))` THEN
  SUBGOAL_THEN
   `!w. rh_shares_base ((joinw:idx->idx) w) = ixunit /\
        (!i. i IN J
             ==> rh_shares_part (IMAGE INL J UNION IMAGE INR K) (joinw w)
                   (INL i) =
                 rh_shares_part (J:B->bool) (rh_shares_base w) i) /\
        (!j. j IN K
             ==> rh_shares_part (IMAGE INL J UNION IMAGE INR K) (joinw w)
                   (INR j) =
                 group_inv (g:idx group) (rh_shares_part (K:C->bool) w j))`
  (LABEL_TAC "cc") THENL
   [ASM_SMT_TAC[rh_shares_base; TR_BASIC_IXPAIR; rh_shares_part;
     TR_BASIC_IXAPP_IXFUN; FUN_IN_IMAGE; rh_read_sum_elim];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN rh_shares (K:C->bool) (g:idx group)
               (rh_shares (J:B->bool) g (group_carrier g) (\e:idx. e))
               rh_shares_base
        ==> (joinw:idx->idx) w IN
            rh_shares (IMAGE INL J UNION IMAGE INR K) g {ixunit}
              (\e. group_id g)`
  (LABEL_TAC "mL") THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    USE_THEN "mK" (MP_TAC o SPEC `w:idx`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mJ" (MP_TAC o SPEC `rh_shares_base (w:idx)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "joinw" THEN REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`ixunit`;
      `rh_read_sum_elim (rh_shares_part (J:B->bool) (rh_shares_base w))
         (\j. group_inv (g:idx group) (rh_shares_part (K:C->bool) w j))`] THEN
    ASM_SIMP_TAC[IN_SING; FORALL_IN_UNION; FORALL_IN_IMAGE; rh_read_sum_elim;
      GROUP_INV; RH_READ_FRESH_GROUP_SUM_SUM; RH_LABEL_READ_GROUP_SUM_INV; ETA_AX;
      GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (joinw:idx->idx)
          (rh_shares (K:C->bool) g
             (rh_shares (J:B->bool) g (group_carrier g) (\e:idx. e))
             rh_shares_base) =
    rh_shares (IMAGE INL J UNION IMAGE INR K) g {ixunit}
      (\e. group_id (g:idx group))`
  (LABEL_TAC "im") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `r:idx` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:idx` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`IMAGE INL (J:B->bool) UNION IMAGE INR (K:C->bool)`;
                   `g:idx group`; `{ixunit}`; `\e:idx. group_id (g:idx group)`;
                   `r:idx`] RH_SHARES_IN) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "req" o SYM)))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_UNION; FORALL_IN_IMAGE]) THEN
    EXISTS_TAC
     `ixpair (ixpair (group_sum (g:idx group) (J:B->bool)
                        (\i. rh_shares_part (IMAGE INL J UNION
                                IMAGE INR (K:C->bool)) r (INL i)))
                     (ixfun J (\i. rh_shares_part (IMAGE INL J UNION
                                IMAGE INR K) r (INL i))))
             (ixfun K (\j. group_inv g (rh_shares_part (IMAGE INL J UNION
                                IMAGE INR K) r (INR j))))` THEN
    CONJ_TAC THENL
     [USE_THEN "req" (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      EXPAND_TAC "joinw" THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ;
        FORALL_IN_UNION; FORALL_IN_IMAGE; rh_read_sum_elim;
        RH_READ_FRESH_PART_PAIR; RH_READ_FRESH_BASE_PAIR; GROUP_INV_INV];
      REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
      ASM_SMT_TAC[GROUP_SUM; GROUP_INV; RH_READ_FRESH_BASE_PAIR;
        RH_LABEL_READ_GROUP_SUM_INV; GROUP_RINV_EQ; RH_READ_FRESH_GROUP_SUM_SUM]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_baseline] THEN MATCH_MP_TAC RH_PRICE_CENTER_CONGR THEN
  MAP_EVERY EXISTS_TAC [`rh_triv_av (k:A ring)`; `joinw:idx->idx`] THEN
  ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_BOT; RH_SHARES_FINITE] THEN
  MATCH_MP_TAC RH_VIEW_CENTER_EXT THEN
  MAP_EVERY X_GEN_TAC [`p:real^2`; `w:idx`; `w':idx`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_READ; RH_VIEW_REL_BOT] THEN
  ASM_CASES_TAC
   `w IN rh_shares (K:C->bool) (g:idx group)
           (rh_shares (J:B->bool) g (group_carrier g) (\e:idx. e))
           rh_shares_base` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `w' IN rh_shares (K:C->bool) (g:idx group)
           (rh_shares (J:B->bool) g (group_carrier g) (\e:idx. e))
           rh_shares_base` THEN
  ASM_SIMP_TAC[IN_SING; IMP_CONJ; FORALL_IN_UNION; FORALL_IN_IMAGE;
    rh_read_sum_elim; GROUP_INV_EQ]);;

let RH_READ_FRESH_BOT_SUP_COPIES = prove
 (`!D (s:real^2->bool) (f:idx->A).
        FINITE s
        ==> rh_view_sup (rh_view_bot D) (rh_view_copies D s f) =
            rh_view_copies D s f`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT;
    RH_VIEW_REL_COPIES]);;

let RH_COLD_PRICE_MASK_COST_FRESH = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_price_mask_cost k P K g
              (rh_view_read J g (rh_view_bot (group_carrier g)) (\e. e) s)
              rh_shares_base t =
            rh_cold_price_fresh_cost k P K g t -
            rh_cold_price_fresh_cost k P (IMAGE INL J UNION IMAGE INR K) g
              (rh_read_sum_elim s t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN IMAGE INL (J:B->bool) UNION IMAGE INR (K:C->bool)
        ==> FINITE (rh_read_sum_elim (s:B->real^2->bool)
                      (t:C->real^2->bool) c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; rh_read_sum_elim];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_price_mask_cost; RH_READ_FRESH_CENTER_READ_READ_FRESH;
    RH_READ_FRESH_CENTER_READ_FRESH; RH_COLD_PRICE_FRESH_COST_EQ;
    RH_READ_TOTAL_SUM_ELIM; FINITE_UNION; FINITE_IMAGE]);;

let RH_COLD_PRICE_MASK_COST_COPIES = prove
 (`!(k:A ring) (P:plane_price) (a:B) (K:C->bool)
    (g:idx group) (r:real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE r /\ FINITE K /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_price_mask_cost k P K g
              (rh_view_copies (group_carrier g) r (\e. e)) (\e. e) t =
            rh_cold_price_fresh_cost k P K g t -
            rh_cold_price_fresh_cost k P (IMAGE INL {a} UNION IMAGE INR K) g
              (rh_read_sum_elim (\i. r) t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_SIMP_TAC[GSYM RH_COLD_PRICE_MASK_COST_FRESH; FINITE_SING] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`; `K:C->bool`; `g:idx group`;
                 `rh_view_read {a:B} (g:idx group)
                    (rh_view_bot (group_carrier g):(real^2)view) (\e:idx. e)
                    (\i. (r:real^2->bool))`;
                 `rh_shares_base`; `t:C->real^2->bool`]
    RH_PRICE_MASK_COST_CENTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_VIEW_CENTER_READ_SINGLE; RH_VIEW_REL_BOT;
    RH_READ_FRESH_BOT_SUP_COPIES] THEN
  ASM_SIMP_TAC[RH_PRICE_MASK_COST_CENTER] THEN
  ASM_SMT_TAC[RH_PRICE_MASK_COST_COMAP; ETA_AX; RH_SHARES_FINITE; FINITE_SING;
    RH_VIEW_REL_COPIES; RH_SHARES_BASE_SURJECTIVE]);;
