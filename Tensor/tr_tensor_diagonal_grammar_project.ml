(* ------------------------------------------------------------------------- *)
(* Projections of knits (forgetting record information) map balanced         *)
(* configurations to balanced configurations; unique liftability gives       *)
(* value-preserving refinements of kits. Economical recoding of sockets as   *)
(* number pairs, trimming of key alphabets, decks (knits with a layer of     *)
(* local numerical states) and the regrouping of bundle values by            *)
(* structural configurations.                                                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_grammar_knit.ml):      *)
(* - A projection of U to L is a function forget with the predicate          *)
(*   tr_tensor_diagonal_knit_proj U L forget (records to records, terminal,  *)
(*   bit, charge, heat preserved, compatible sockets). Its action on         *)
(*   configurations, tr_tensor_diagonal_knit_proj_cfg forget, is             *)
(*   tr_tensor_diagonal_mmap forget.                                         *)
(* - TR_TENSOR_DIAGONAL_KNIT_PROJ_EQUIV_FIBER and                            *)
(*   TR_TENSOR_DIAGONAL_KNIT_PROJ_BIJECTIVE_CFG are stated with BIJ on sets; *)
(*   lifts g are canonical (EXTENSIONAL on the vertex set). The hypothesis   *)
(*   of TR_TENSOR_DIAGONAL_KNIT_PROJ_BIJECTIVE_CFG quantifies over vertex    *)
(*   sets of numbers.                                                        *)
(* - A refinement of kits is tr_tensor_diagonal_kit_refines U L forget (the  *)
(*   bijectivity at every bit vector is BIJ of                               *)
(*   tr_tensor_diagonal_knit_proj_cfg forget between configuration sets).    *)
(* - tr_tensor_diagonal_same_matches and TR_TENSOR_DIAGONAL_SOCKET_RECODE    *)
(*   take the record set; tr_tensor_diagonal_kit_trim replaces the key set   *)
(*   by the keys used (sockets are unchanged values).                        *)
(* - A deck is a record (knit, rule), type (R,K,D,S)tr_tensor_diagonal_deck, *)
(*   with validity tr_tensor_diagonal_deck b L; tr_tensor_diagonal_deck_full *)
(*   L is a kit with records the pairs (record, state)                       *)
(*   (tr_tensor_diagonal_sigma) and keys K CROSS num; its projection to the  *)
(*   knit of the deck is FST (TR_TENSOR_DIAGONAL_DECK_PROJ).                 *)
(*   tr_tensor_diagonal_deck_weight takes the bit vector x.                  *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_SUM_PI_FIBER is stated for real values (its  *)
(*   use).                                                                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_grammar_knit.ml";;
needs "Tensor/tr_tensor_diagonal_patch_local.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_knit_mass = new_definition
 `tr_tensor_diagonal_knit_mass (L:(R,K,D)tr_tensor_diagonal_knit) base m =
    tr_tensor_diagonal_mnsum m (\r. base EXP tr_tensor_diagonal_knit_heat L r)`;;

(* ------------------------------------------------------------------------- *)
(* Projections.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_knit_proj = new_definition
 `tr_tensor_diagonal_knit_proj (U:(R,K,D)tr_tensor_diagonal_knit)
               (L:(S,M,D)tr_tensor_diagonal_knit) (forget:R->S) <=>
    (!r. r IN tr_tensor_diagonal_knit_R U ==> forget r IN tr_tensor_diagonal_knit_R L) /\
    (!r. r IN tr_tensor_diagonal_knit_R U ==> tr_tensor_diagonal_knit_terminal L (forget r) = tr_tensor_diagonal_knit_terminal U r) /\
    (!r. r IN tr_tensor_diagonal_knit_R U ==> (tr_tensor_diagonal_knit_bit L (forget r) <=> tr_tensor_diagonal_knit_bit U r)) /\
    (!r. r IN tr_tensor_diagonal_knit_R U ==> tr_tensor_diagonal_knit_charge L (forget r) = tr_tensor_diagonal_knit_charge U r) /\
    (!r. r IN tr_tensor_diagonal_knit_R U ==> tr_tensor_diagonal_knit_heat L (forget r) = tr_tensor_diagonal_knit_heat U r) /\
    (!r s i j. r IN tr_tensor_diagonal_knit_R U /\ s IN tr_tensor_diagonal_knit_R U /\ i < 4 /\ j < 4 /\
               tr_tensor_diagonal_knit_sock U r i = tr_tensor_diagonal_swap (tr_tensor_diagonal_knit_sock U s j)
               ==> tr_tensor_diagonal_knit_sock L (forget r) i =
                   tr_tensor_diagonal_swap (tr_tensor_diagonal_knit_sock L (forget s) j))`;;

let tr_tensor_diagonal_knit_proj_cfg = new_definition
 `tr_tensor_diagonal_knit_proj_cfg (forget:R->S) (m:R->num) = tr_tensor_diagonal_mmap forget m`;;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_MATCHES_OF = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p
    (V:A->bool) G f.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v IN tr_tensor_diagonal_knit_R U) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock U) f)
     ==> tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) (\v. p (f v)))`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_proj; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_BAL_OF = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m /\
     tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock U) m
     ==> tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock L) (tr_tensor_diagonal_mmap p m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_BAL_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_KNIT_PROJ_MATCHES_OF]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_COST_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> tr_tensor_diagonal_knit_cost L (tr_tensor_diagonal_mmap p m) = tr_tensor_diagonal_knit_cost U m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    tr_tensor_diagonal_knit_cost;
    TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; FUN_EQ_THM; ISUM_EQ; tr_tensor_diagonal_knit_proj]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_MASS_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p base m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> tr_tensor_diagonal_knit_mass L base (tr_tensor_diagonal_mmap p m) = tr_tensor_diagonal_knit_mass U base m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    tr_tensor_diagonal_knit_mass;
    TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB; NSUM_EQ; tr_tensor_diagonal_knit_proj]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_ROOTS_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> tr_tensor_diagonal_knit_roots L (tr_tensor_diagonal_mmap p m) = tr_tensor_diagonal_knit_roots U m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:num->bool`; `f:num->R`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; tr_tensor_diagonal_knit_roots] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG; tr_tensor_diagonal_knit_proj]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_EXPOSES_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> (tr_tensor_diagonal_knit_exposes L x (tr_tensor_diagonal_mmap p m) <=> tr_tensor_diagonal_knit_exposes U x m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB; tr_tensor_diagonal_knit_proj]);;

let TR_TENSOR_DIAGONAL_GPROJ_MULTISET_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) (tr_tensor_diagonal_mmap p m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
    tr_tensor_diagonal_knit_proj]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_VALID_IFF = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x m.
     tr_tensor_diagonal_knit_proj U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R U) m
     ==> (tr_tensor_diagonal_knit_valid U x m <=>
          tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock U) m /\ tr_tensor_diagonal_knit_valid L x (tr_tensor_diagonal_mmap p m))`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_KNIT_PROJ_ROOTS_MAP;
    TR_TENSOR_DIAGONAL_KNIT_PROJ_EXPOSES_MAP; TR_TENSOR_DIAGONAL_GPROJ_MULTISET_MAP;
      TR_TENSOR_DIAGONAL_KNIT_PROJ_BAL_OF]);;

let TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG = prove
 (`!(V:A->bool) G (s:A#num->K#K) s'.
     tr_tensor_diagonal_map V G /\ (!d. d IN tr_tensor_diagonal_dart V ==> s d = s' d)
     ==> (tr_tensor_diagonal_map_match V G s <=> tr_tensor_diagonal_map_match V G s')`,
  REWRITE_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_map] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG_G = prove
 (`!(V:A->bool) G H (s:A#num->K#K).
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = H d)
     ==> (tr_tensor_diagonal_map_match V G s <=> tr_tensor_diagonal_map_match V H s)`,
  REWRITE_TAC[tr_tensor_diagonal_map_match] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GPROJ_ON_PORTS_CONG = prove
 (`!(V:A->bool) (sock:X->num->K) f f' d.
     (!v. v IN V ==> f v = f' v) /\ d IN tr_tensor_diagonal_dart V
     ==> tr_tensor_diagonal_on_ports sock f d = tr_tensor_diagonal_on_ports sock f' d`,
  SIMP_TAC[tr_tensor_diagonal_on_ports; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_GPROJ_MMAP_LIFT = prove
 (`!(V:A->bool) (p:R->S) g f.
     FINITE V /\ (!v. v IN V ==> p (g v) = f v)
     ==> tr_tensor_diagonal_mmap p (tr_tensor_diagonal_multiset_tab V g) = tr_tensor_diagonal_multiset_tab V f`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG]);;

let TR_TENSOR_DIAGONAL_GPROJ_VALID_LIFT = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x (V:A->bool) f G g.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_proj U L p /\
     tr_tensor_diagonal_knit_valid L x (tr_tensor_diagonal_multiset_tab V f) /\ FINITE V /\
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f) /\
     (!v. v IN V ==> g v IN tr_tensor_diagonal_knit_R U /\ p (g v) = f v)
     ==> (tr_tensor_diagonal_knit_valid U x (tr_tensor_diagonal_multiset_tab V g) <=>
          tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock U) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GPROJ_MMAP_LIFT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:(R,K,D)tr_tensor_diagonal_knit`; `L:(S,M,D)tr_tensor_diagonal_knit`; `p:R->S`; `x:num->bool`;
                 `tr_tensor_diagonal_multiset_tab (V:A->bool) (g:A->R)`] TR_TENSOR_DIAGONAL_KNIT_PROJ_VALID_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BAL_TAB] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `H:A#num->A#num` STRIP_ASSUME_TAC);
    DISCH_TAC THEN EXISTS_TAC `G:A#num->A#num` THEN ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_MATCHES_OF; TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG;
    TR_TENSOR_DIAGONAL_GPROJ_ON_PORTS_CONG; TR_TENSOR_DIAGONAL_MAP_MATCH_UNIQUE;
    TR_TENSOR_DIAGONAL_KNIT_VALID_SOCK_INJ; TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG_G]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_EQUIV_FIBER = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x c
    (V:A->bool) f G.
     tr_tensor_diagonal_knit b U /\ tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_proj U L p /\
     c IN tr_tensor_diagonal_knit_cfg L x /\ FINITE V /\ tr_tensor_diagonal_multiset_tab V f = c /\
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f)
     ==> BIJ (\g. tr_tensor_diagonal_multiset_tab V g)
           {g | EXTENSIONAL V g /\
                (!v. v IN V ==> g v IN tr_tensor_diagonal_knit_R U /\ p (g v) = f v) /\
                tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock U) g)}
           {u | u IN tr_tensor_diagonal_knit_cfg U x /\ tr_tensor_diagonal_knit_proj_cfg p u = c}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `c IN tr_tensor_diagonal_knit_cfg (L:(S,M,D)tr_tensor_diagonal_knit) x` THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->S) = c` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM; tr_tensor_diagonal_knit_proj_cfg] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GPROJ_VALID_LIFT; TR_TENSOR_DIAGONAL_GPROJ_MMAP_LIFT];
    MAP_EVERY X_GEN_TAC [`g:A->R`; `g':A->R`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:A` THEN
    ASM_CASES_TAC `(v:A) IN V` THENL
     [MP_TAC(ISPECL [`V:A->bool`; `f:A->S`; `p:R->S`; `g:A->R`; `g':A->R`] TR_TENSOR_DIAGONAL_MULTISET_TAB_EXT) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_VALID_INJ];
      RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]) THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `u:R->num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_knit_R (U:(R,K,D)tr_tensor_diagonal_knit)`; `p:R->S`; `u:R->num`;
                   `V:A->bool`; `f:A->S`] TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB_OF_MAP_EQ) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_knit_valid]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (V:A->bool) (g:A->R)` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG; RESTRICTION;
      TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
      TR_TENSOR_DIAGONAL_GPROJ_VALID_LIFT]]);;

let TR_TENSOR_DIAGONAL_KNIT_PROJ_BIJECTIVE_CFG = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x.
     tr_tensor_diagonal_knit b U /\ tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_proj U L p /\
     (!(W:num->bool) G f.
        FINITE W /\ tr_tensor_diagonal_map W G /\ (!v. v IN W ==> f v IN tr_tensor_diagonal_knit_R L) /\
        tr_tensor_diagonal_knit_valid L x (tr_tensor_diagonal_multiset_tab W f) /\
        tr_tensor_diagonal_map_match W G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f)
        ==> ?!g. EXTENSIONAL W g /\
                 (!v. v IN W ==> g v IN tr_tensor_diagonal_knit_R U /\ p (g v) = f v) /\
                 tr_tensor_diagonal_map_match W G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock U) g))
     ==> BIJ (tr_tensor_diagonal_knit_proj_cfg p) (tr_tensor_diagonal_knit_cfg U x) (tr_tensor_diagonal_knit_cfg L x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))) THEN
  SUBGOAL_THEN `!u. u IN tr_tensor_diagonal_knit_cfg (U:(R,K,D)tr_tensor_diagonal_knit) x
                    ==> tr_tensor_diagonal_knit_proj_cfg (p:R->S) u IN tr_tensor_diagonal_knit_cfg (L:(S,M,D)tr_tensor_diagonal_knit) x`
  (LABEL_TAC "in") THENL
   [REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_proj_cfg] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_VALID_IFF; tr_tensor_diagonal_knit_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN tr_tensor_diagonal_knit_cfg (L:(S,M,D)tr_tensor_diagonal_knit) x
                    ==> ?!u. u IN tr_tensor_diagonal_knit_cfg (U:(R,K,D)tr_tensor_diagonal_knit) x /\ tr_tensor_diagonal_knit_proj_cfg (p:R->S) u = c`
  (LABEL_TAC "uq") THENL
   [X_GEN_TAC `c:S->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_knit_valid (L:(S,M,D)tr_tensor_diagonal_knit) x c` ASSUME_TAC THENL
     [ASM_MESON_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (L:(S,M,D)tr_tensor_diagonal_knit)) c` MP_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_knit_valid]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`W:num->bool`; `f:num->S`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:(S,M,D)tr_tensor_diagonal_knit`; `x:num->bool`; `c:S->num`; `W:num->bool`; `f:num->S`]
      TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `G:num#num->num#num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`b:num`; `U:(R,K,D)tr_tensor_diagonal_knit`; `L:(S,M,D)tr_tensor_diagonal_knit`; `p:R->S`;
                   `x:num->bool`; `c:S->num`; `W:num->bool`; `f:num->S`; `G:num#num->num#num`]
      TR_TENSOR_DIAGONAL_KNIT_PROJ_EQUIV_FIBER) THEN
    ASM_SMT_TAC[BIJ; INJ; SURJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

(* ------------------------------------------------------------------------- *)
(* Refinements of kits.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_kit_refines = new_definition
 `tr_tensor_diagonal_kit_refines (U:(R,K,D)tr_tensor_diagonal_kit)
                 (L:(S,M,D)tr_tensor_diagonal_kit) (forget:R->S) <=>
    tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit U) (tr_tensor_diagonal_kit_knit L) forget /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) ==> tr_tensor_diagonal_kit_wt L (forget r) = tr_tensor_diagonal_kit_wt U r) /\
    (!x. BIJ (tr_tensor_diagonal_knit_proj_cfg forget) (tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit U) x)
             (tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit L) x))`;;

let TR_TENSOR_DIAGONAL_KIT_REFINES_WEIGHT_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_kit) (L:(S,M,D)tr_tensor_diagonal_kit) p m.
     tr_tensor_diagonal_kit_refines U L p /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) m
     ==> tr_tensor_diagonal_kit_weight L (tr_tensor_diagonal_mmap p m) = tr_tensor_diagonal_kit_weight U m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    tr_tensor_diagonal_kit_weight;
    TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB; IPRODUCT_EQ; tr_tensor_diagonal_kit_refines]);;

let TR_TENSOR_DIAGONAL_GPROJ_CP_BIJ = prove
 (`!(k:K->bool) (s:K->A->bool) (t:K->B->bool) h.
     (!i. i IN k ==> BIJ (h i) (s i) (t i))
     ==> BIJ (\c. RESTRICTION k (\i. h i (c i))) (cartesian_product k s) (cartesian_product k t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!i x. i IN k /\ x IN (s:K->A->bool) i ==> (h:K->A->B) i x IN (t:K->B->bool) i) /\
                (!i x y. i IN k /\ x IN s i /\ y IN s i /\ h i x = h i y ==> x = y) /\
                (!i y. i IN k /\ y IN t i ==> ?x. x IN s i /\ h i x = y)`
  MP_TAC THENL [ASM_SMT_TAC[]; POP_ASSUM(K ALL_TAC)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") ASSUME_TAC)) THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; FUN_EQ_THM; RESTRICTION];
    X_GEN_TAC `y:K->B` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?c. !i. i IN k ==> (c:K->A) i IN (s:K->A->bool) i /\ (h:K->A->B) i (c i) = (y:K->B) i`
    MP_TAC THENL [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "inj" (K ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_TAC `c:K->A`) THEN EXISTS_TAC `RESTRICTION (k:K->bool) (c:K->A)` THEN
    ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM]]);;

let TR_TENSOR_DIAGONAL_GPROJ_SUM_BIJ = prove
 (`!(h:A->B) s t g. BIJ h s t ==> sum t g = sum s (\x. g (h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (h:A->B) s` SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `sum s ((g:B->real) o (h:A->B))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_IMAGE THEN ASM_MESON_TAC[]; REWRITE_TAC[o_DEF]]);;

let TR_TENSOR_DIAGONAL_GPROJ_ISUM_BIJ = prove
 (`!(h:A->B) s t g. BIJ h s t ==> isum t g = isum s (\x. g (h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (h:A->B) s` SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `isum s ((g:B->int) o (h:A->B))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_IMAGE THEN ASM_MESON_TAC[]; REWRITE_TAC[o_DEF]]);;

let TR_TENSOR_DIAGONAL_KIT_REFINES_VALUE = prove
 (`!(Ix:I->bool) b (U:I->(R,K,D)tr_tensor_diagonal_kit)
    (L:I->(S,M,D)tr_tensor_diagonal_kit) p C x j.
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_kit (b i) (U i) /\ tr_tensor_diagonal_kit (b i) (L i) /\
                      tr_tensor_diagonal_kit_refines (U i) (L i) (p i))
     ==> tr_tensor_diagonal_bundle_value Ix U C x j = tr_tensor_diagonal_bundle_value Ix L C x j`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")) THEN
  REWRITE_TAC[tr_tensor_diagonal_bundle_value] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((L:I->(S,M,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_proj_cfg ((p:I->R->S) i)`] TR_TENSOR_DIAGONAL_GPROJ_CP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_kit_refines]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_GPROJ_SUM_BIJ th]) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `c:I->R->num` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i))
                                  (tr_tensor_diagonal_kit_knit ((L:I->(S,M,D)tr_tensor_diagonal_kit) i)) ((p:I->R->S) i) /\
                                tr_tensor_diagonal_kit_refines (U i) (L i) (p i) /\
                                tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U i))) ((c:I->R->num) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "h" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`)) THEN
    SIMP_TAC[tr_tensor_diagonal_kit_refines] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`) o check (fun th -> is_forall(concl th) &&
      is_imp(snd(strip_forall(concl th))) &&
      can (find_term (fun t -> t = `tr_tensor_diagonal_knit_cfg:(R,K,D)tr_tensor_diagonal_knit->(num->bool)->(R->num)->bool`)) (concl th))) THEN
    SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_bundle_cost Ix (L:I->(S,M,D)tr_tensor_diagonal_kit)
                  (RESTRICTION Ix (\i. tr_tensor_diagonal_knit_proj_cfg ((p:I->R->S) i) ((c:I->R->num) i))) =
                tr_tensor_diagonal_bundle_cost Ix (U:I->(R,K,D)tr_tensor_diagonal_kit) c`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_bundle_cost; FUN_EQ_THM; ISUM_EQ; RESTRICTION;
     tr_tensor_diagonal_knit_proj_cfg; TR_TENSOR_DIAGONAL_KNIT_PROJ_COST_MAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[IPRODUCT_EQ; RESTRICTION; tr_tensor_diagonal_knit_proj_cfg;
    TR_TENSOR_DIAGONAL_KIT_REFINES_WEIGHT_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Economical coding of sockets; trimming the key alphabet.                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_same_matches = new_definition
 `tr_tensor_diagonal_same_matches (Xs:X->bool) (s:X->num->K#K) (t:X->num->M#M) <=>
    !x i y j. x IN Xs /\ y IN Xs /\ i < 4 /\ j < 4
              ==> (s x i = tr_tensor_diagonal_swap (s y j) <=> t x i = tr_tensor_diagonal_swap (t y j))`;;

let TR_TENSOR_DIAGONAL_GPROJ_KEYS = prove
 (`!(R:A->bool) (sk:A->num->K#K).
     FINITE R
     ==> FINITE {k | ?r p. r IN R /\ p < 4 /\ (k = FST (sk r p) \/ k = SND (sk r p))} /\
         CARD {k | ?r p. r IN R /\ p < 4 /\ (k = FST (sk r p) \/ k = SND (sk r p))} <= CARD R * 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{k | ?r p. r IN R /\ p < 4 /\ (k = FST ((sk:A->num->K#K) r p) \/ k = SND (sk r p))} =
    IMAGE (\z. if SND (SND z) then FST (sk (FST z) (FST (SND z))) else SND (sk (FST z) (FST (SND z))))
          ((R:A->bool) CROSS ({p:num | p < 4} CROSS (:bool)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_UNIV; EXISTS_BOOL_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_BOOL; FINITE_IMAGE; CARD_IMAGE_LE; CARD_CROSS;
    CARD_NUMSEG_LT; CARD_BOOL]);;

let TR_TENSOR_DIAGONAL_GPROJ_MAX_LT = prove
 (`!a b c. MAX a b < c <=> a < c /\ b < c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_SOCKET_RECODE = prove
 (`!(Xs:X->bool) (s:X->num->K#K) P.
     FINITE Xs
     ==> ?t:X->num->num#num.
           tr_tensor_diagonal_same_matches Xs s t /\
           (!x i. x IN Xs /\ i < 4
                  ==> MAX (FST (t x i)) (SND (t x i)) < CARD Xs * 16) /\
           (!x i. x IN Xs /\ P x /\ i < 4
                  ==> MAX (FST (t x i)) (SND (t x i)) <
                      CARD {y | y IN Xs /\ P y} * 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Xs:X->bool`; `s:X->num->K#K`] TR_TENSOR_DIAGONAL_GPROJ_KEYS) THEN
  MP_TAC(ISPECL [`{y | y IN Xs /\ P y}:X->bool`; `s:X->num->K#K`] TR_TENSOR_DIAGONAL_GPROJ_KEYS) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ABBREV_TAC `KA = {k | ?r p. r IN Xs /\ p < 4 /\ (k = FST ((s:X->num->K#K) r p) \/ k = SND (s r p))}` THEN
  ABBREV_TAC `KP = {k | ?r p. r IN {y | y IN Xs /\ P y} /\ p < 4 /\
                            (k = FST ((s:X->num->K#K) r p) \/ k = SND (s r p))}` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!x i. x IN Xs /\ i < 4 ==> FST ((s:X->num->K#K) x i) IN KA /\ SND (s x i) IN KA) /\
                (!x i. x IN Xs /\ P x /\ i < 4 ==> FST (s x i) IN KP /\ SND (s x i) IN KP) /\
                (KP:K->bool) SUBSET KA` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["KP"; "KA"] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`KP:K->bool`; `{i:num | i < CARD(KP:K->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:K->num` (X_CHOOSE_THEN `d1:num->K` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`KA DIFF KP:K->bool`; `{i:num | i < CARD(KA DIFF KP:K->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FINITE_DIFF; IN_ELIM_THM; CARD_DIFF; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:K->num` (X_CHOOSE_THEN `d2:num->K` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `enc = \k:K. if k IN KP then (e1:K->num) k else CARD(KP:K->bool) + (e2:K->num) k` THEN
  EXISTS_TAC `\x:X i:num. ((enc:K->num) (FST ((s:X->num->K#K) x i)), enc (SND (s x i)))` THEN
  REWRITE_TAC[tr_tensor_diagonal_same_matches; tr_tensor_diagonal_swap; TR_TENSOR_DIAGONAL_GPROJ_MAX_LT] THEN
  ASM_SMT_TAC[CARD_SUBSET]);;

let TR_TENSOR_DIAGONAL_SAME_MATCHES_MATCH_IFF = prove
 (`!(Xs:X->bool) (s:X->num->K#K) (t:X->num->M#M) (V:A->bool) G f.
     tr_tensor_diagonal_same_matches Xs s t /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v IN Xs)
     ==> (tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports s f) <=>
          tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports t f))`,
  ASM_SMT_TAC[tr_tensor_diagonal_same_matches; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let tr_tensor_diagonal_kit_trim = new_definition
 `tr_tensor_diagonal_kit_trim (U:(R,K,D)tr_tensor_diagonal_kit) =
    tr_tensor_diagonal_mk_kit
      (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit U))
         (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit U))
         {k | ?r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ p < 4 /\
                    (k = FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p) \/
                     k = SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))}
         (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U)) (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U))
         (tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U)))
      (tr_tensor_diagonal_kit_wt U)`;;

let TR_TENSOR_DIAGONAL_KIT_TRIM = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit).
     tr_tensor_diagonal_kit b U ==> tr_tensor_diagonal_kit b (tr_tensor_diagonal_kit_trim U)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit;
    tr_tensor_diagonal_kit_wt; tr_tensor_diagonal_knit; tr_tensor_diagonal_knit_R;
    tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_K;
    tr_tensor_diagonal_knit_sock] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_KIT_TRIM_FINITE_KEY = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit).
     tr_tensor_diagonal_kit b U ==> FINITE (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_kit_trim U)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit;
    tr_tensor_diagonal_knit_K; TR_TENSOR_DIAGONAL_GPROJ_KEYS; tr_tensor_diagonal_knit]);;

let TR_TENSOR_DIAGONAL_KIT_CARD_TRIM_KEY = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit).
     tr_tensor_diagonal_kit b U
     ==> CARD (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_kit_trim U))) <=
         CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) * 8`,
  ASM_SIMP_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit;
    tr_tensor_diagonal_knit_K; TR_TENSOR_DIAGONAL_GPROJ_KEYS; tr_tensor_diagonal_knit]);;

let TR_TENSOR_DIAGONAL_GPROJ_MMAP_ID = prove
 (`!m:A->num. tr_tensor_diagonal_mmap (\r. r) m = m`,
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_GSOCK_MMAP_INJ_APPLY]);;

let TR_TENSOR_DIAGONAL_GPROJ_BIJ_ID = prove
 (`!s:A->bool. BIJ (\x. x) s s`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GPROJ_PROJ_CFG_ID = prove
 (`tr_tensor_diagonal_knit_proj_cfg (\r:A. r) = (\m. m)`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_knit_proj_cfg; TR_TENSOR_DIAGONAL_GPROJ_MMAP_ID]);;

let TR_TENSOR_DIAGONAL_KIT_TRIM_REFINES = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit).
     tr_tensor_diagonal_kit b U ==> tr_tensor_diagonal_kit_refines (tr_tensor_diagonal_kit_trim U) U (\r. r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_kit_refines; tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit;
    tr_tensor_diagonal_kit_wt; tr_tensor_diagonal_knit_proj; tr_tensor_diagonal_knit_cfg;
    tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_roots; tr_tensor_diagonal_knit_exposes;
    tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_bit;
    tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_knit_charge; tr_tensor_diagonal_knit_heat;
    TR_TENSOR_DIAGONAL_GPROJ_PROJ_CFG_ID; TR_TENSOR_DIAGONAL_GPROJ_BIJ_ID]);;

(* ------------------------------------------------------------------------- *)
(* Numerical layers.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_socket_pair = new_definition
 `tr_tensor_diagonal_socket_pair (s:K#K) (t:M#M) = ((FST s,FST t),(SND s,SND t))`;;

let TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP = prove
 (`!(a:K#K) (b:M#M) c d.
     tr_tensor_diagonal_socket_pair a b = tr_tensor_diagonal_swap (tr_tensor_diagonal_socket_pair c d) <=>
     a = tr_tensor_diagonal_swap c /\ b = tr_tensor_diagonal_swap d`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_socket_pair; tr_tensor_diagonal_swap; PAIR_EQ] THEN
  MESON_TAC[]);;

let tr_tensor_diagonal_deck_INDUCT,tr_tensor_diagonal_deck_RECURSION = define_type
 "tr_tensor_diagonal_deck =
    tr_tensor_diagonal_mk_deck ((A,B,C)tr_tensor_diagonal_knit)
                               (A->(D)tr_tensor_diagonal_local_rule)";;

let tr_tensor_diagonal_deck_knit = define
 `tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_mk_deck (L:(R,K,D)tr_tensor_diagonal_knit)
                           (rl:R->(S)tr_tensor_diagonal_local_rule)) = L`;;

let tr_tensor_diagonal_deck_rule = define
 `tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_mk_deck (L:(R,K,D)tr_tensor_diagonal_knit)
                           (rl:R->(S)tr_tensor_diagonal_local_rule)) = rl`;;

let tr_tensor_diagonal_deck = new_definition
 `tr_tensor_diagonal_deck b (L:(R,K,D,S)tr_tensor_diagonal_deck) <=>
    tr_tensor_diagonal_knit b (tr_tensor_diagonal_deck_knit L) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L) ==> tr_tensor_diagonal_local_rule (tr_tensor_diagonal_deck_rule L r)) /\
    (!r s. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L) /\
           s IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)
           ==> abs (tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_deck_rule L r) s) <= &1)`;;

let tr_tensor_diagonal_deck_full = new_definition
 `tr_tensor_diagonal_deck_full (L:(R,K,D,S)tr_tensor_diagonal_deck) =
    tr_tensor_diagonal_mk_kit
      (tr_tensor_diagonal_mk_knit
         (tr_tensor_diagonal_sigma (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L))
                   (\r. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)))
         (\w. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_deck_knit L) (FST w))
         (\w. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_deck_knit L) (FST w))
         (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_deck_knit L) CROSS (:num))
         (\w i. tr_tensor_diagonal_socket_pair (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit L) (FST w) i)
                  (tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_deck_rule L (FST w)) (SND w) i))
         (\w. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_deck_knit L) (FST w))
         (\w. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) (FST w)))
      (\w. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_deck_rule L (FST w)) (SND w))`;;

let TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool) w.
     w IN tr_tensor_diagonal_sigma Ix V <=> FST w IN Ix /\ SND w IN V (FST w)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_sigma; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i)) ==> FINITE (tr_tensor_diagonal_sigma Ix V)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_sigma; FINITE_PRODUCT_DEPENDENT]);;

let TR_TENSOR_DIAGONAL_GPROJ_SOCKET_PAIR_EQ = prove
 (`!(a:K#K) (b:M#M) c d.
     tr_tensor_diagonal_socket_pair a b = tr_tensor_diagonal_socket_pair c d <=> a = c /\ b = d`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_socket_pair; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC = prove
 (`!(L:(R,K,D,S)tr_tensor_diagonal_deck).
     tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       tr_tensor_diagonal_sigma (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L))
                 (\r. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)) /\
     tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       (\w. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_deck_knit L) (FST w)) /\
     tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       (\w. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_deck_knit L) (FST w)) /\
     tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       tr_tensor_diagonal_knit_K (tr_tensor_diagonal_deck_knit L) CROSS (:num) /\
     tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       (\w i. tr_tensor_diagonal_socket_pair (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit L) (FST w) i)
                (tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_deck_rule L (FST w)) (SND w) i)) /\
     tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       (\w. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_deck_knit L) (FST w)) /\
     tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) =
       (\w. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) (FST w)) /\
     tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_deck_full L) =
       (\w. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_deck_rule L (FST w)) (SND w))`,
  REWRITE_TAC[tr_tensor_diagonal_deck_full; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_kit_wt;
              tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_bit;
              tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_knit_charge;
              tr_tensor_diagonal_knit_heat]);;

let TR_TENSOR_DIAGONAL_DECK_FULL = prove
 (`!b (L:(R,K,D,S)tr_tensor_diagonal_deck).
     tr_tensor_diagonal_deck b L ==> tr_tensor_diagonal_kit b (tr_tensor_diagonal_deck_full L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_deck] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lr") (LABEL_TAC "ch"))) THEN
  REWRITE_TAC[tr_tensor_diagonal_knit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ty")
    (CONJUNCTS_THEN2 (LABEL_TAC "sk") (LABEL_TAC "snd"))))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit;
    TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA; tr_tensor_diagonal_local_rule];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_socket_pair; IN_CROSS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[o_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_match V G
                  (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)))
                     (\v. FST ((f:num->R#S) v)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
     TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP];
    ALL_TAC] THEN
  REMOVE_THEN "snd" (MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `\v:num. FST ((f:num->R#S) v)`]) THEN
  ASM_SMT_TAC[o_DEF; tr_tensor_diagonal_on_ports; TR_TENSOR_DIAGONAL_GPROJ_SOCKET_PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_DECK_PROJ = prove
 (`!b (L:(R,K,D,S)tr_tensor_diagonal_deck).
     tr_tensor_diagonal_deck b L
     ==> tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) (tr_tensor_diagonal_deck_knit L) FST`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_knit_proj; TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC;
    TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP]);;

let TR_TENSOR_DIAGONAL_DECK_MATCH_FULL = prove
 (`!(L:(R,K,D,S)tr_tensor_diagonal_deck) (V:A->bool) G f.
     tr_tensor_diagonal_map V G
     ==> (tr_tensor_diagonal_map_match V G
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L))) f) <=>
          tr_tensor_diagonal_map_match V G
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit L)) (\v. FST (f v))) /\
          tr_tensor_diagonal_map_match V G
            (tr_tensor_diagonal_local_rule_messages (\v. tr_tensor_diagonal_deck_rule L (FST (f v)))
                                    (\v. SND (f v))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports; TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC;
              tr_tensor_diagonal_local_rule_messages; TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP] THEN
  MESON_TAC[]);;

let tr_tensor_diagonal_deck_weight = new_definition
 `tr_tensor_diagonal_deck_weight (L:(R,K,D,S)tr_tensor_diagonal_deck) x c =
    isum {u | u IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) x /\
              tr_tensor_diagonal_knit_proj_cfg FST u = c}
         (tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_deck_full L))`;;

let TR_TENSOR_DIAGONAL_DECK_LIFT_WEIGHT = prove
 (`!b (L:(R,K,D,S)tr_tensor_diagonal_deck) x c.
     tr_tensor_diagonal_deck b L /\ ~(tr_tensor_diagonal_deck_weight L x c = &0)
     ==> ?u. u IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) x /\
             tr_tensor_diagonal_knit_proj_cfg FST u = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_deck_weight] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ ~b ==> c <=> a /\ ~c ==> b`] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[ISUM_CLAUSES] `!(s:A->bool) (f:A->int). s = {} ==> isum s f = &0`) THEN
  ASM SET_TAC[]);;

let TR_TENSOR_DIAGONAL_GPROJ_CFG_MAP = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_knit) (L:(S,M,D)tr_tensor_diagonal_knit) p x u.
     tr_tensor_diagonal_knit_proj U L p /\ u IN tr_tensor_diagonal_knit_cfg U x
     ==> tr_tensor_diagonal_knit_proj_cfg p u IN tr_tensor_diagonal_knit_cfg L x`,
  REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_proj_cfg] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_VALID_IFF; tr_tensor_diagonal_knit_valid]);;

let TR_TENSOR_DIAGONAL_DECK_WEIGHT_EQ = prove
 (`!b (L:(R,K,D,S)tr_tensor_diagonal_deck) x c (V:A->bool) f G.
     tr_tensor_diagonal_deck b L /\ c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit L) x /\ FINITE V /\
     tr_tensor_diagonal_multiset_tab V f = c /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit L)) f)
     ==> tr_tensor_diagonal_deck_weight L x c =
         isum (cartesian_product V (\v. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L (f v))))
              (\s. if tr_tensor_diagonal_map_match V G
                        (tr_tensor_diagonal_local_rule_messages (\v. tr_tensor_diagonal_deck_rule L (f v)) s)
                   then iproduct V (\v. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_deck_rule L (f v)) (s v))
                   else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> (f:A->R) v IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)) x` THEN
    UNDISCH_TAC `tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->R) = c` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid;
                 tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_knit b (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)) /\
    tr_tensor_diagonal_knit b (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) /\
    tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) (tr_tensor_diagonal_deck_knit L) FST`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_deck; TR_TENSOR_DIAGONAL_DECK_FULL; tr_tensor_diagonal_kit;
                  TR_TENSOR_DIAGONAL_DECK_PROJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full (L:(R,K,D,S)tr_tensor_diagonal_deck))`;
                 `tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)`; `FST:R#S->R`; `x:num->bool`;
                 `c:R->num`; `V:A->bool`; `f:A->R`; `G:A#num->A#num`] TR_TENSOR_DIAGONAL_KNIT_PROJ_EQUIV_FIBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GPROJ_ISUM_BIJ) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[tr_tensor_diagonal_deck_weight; th]) THEN
  REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\g:A->R#S. RESTRICTION V (\v. SND (g v))` THEN
  EXISTS_TAC `\s:A->S. RESTRICTION V (\v. ((f:A->R) v, s v))` THEN
  REWRITE_TAC[IN_ELIM_THM; TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION; FUN_EQ_THM;
     tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports; TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP;
     tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART;
       tr_tensor_diagonal_local_rule_messages];
    X_GEN_TAC `g:A->R#S` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT];
      ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
        TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP;
        tr_tensor_diagonal_local_rule_messages; RESTRICTION; tr_tensor_diagonal_map;
        TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
      ASM_SMT_TAC[tr_tensor_diagonal_kit_weight; TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB;
        TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; IPRODUCT_EQ; RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* Disintegration over projected configurations.                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_SUM_PI_FIBER = prove
 (`!(Ix:I->bool) (Xs:I->X->bool) (Ys:I->Y->bool) prj (g:(I->Y)->real).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Xs i) /\ FINITE (Ys i)) /\
     (!i y. i IN Ix /\ y IN Ys i ==> prj i y IN Xs i)
     ==> sum (cartesian_product Ix Ys) g =
         sum (cartesian_product Ix Xs)
             (\x. sum (cartesian_product Ix (\i. {y | y IN Ys i /\ prj i y = x i}))
                      g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:I->Y. RESTRICTION (Ix:I->bool) (\i. (prj:I->Y->X) i (y i))`; `g:(I->Y)->real`;
                 `cartesian_product (Ix:I->bool) (Ys:I->Y->bool)`;
                 `cartesian_product (Ix:I->bool) (Xs:I->X->bool)`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_MESON_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:I->X` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[FUN_EQ_THM;
    RESTRICTION; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]);;

let tr_tensor_diagonal_cost_gate_coeff = new_definition
 `tr_tensor_diagonal_cost_gate_coeff (C:(D)tr_tensor_diagonal_cost_gate) j q =
    if tr_tensor_diagonal_cost_gate_accept C j q then &2 zpow tr_tensor_diagonal_cost_gate_exponent C j q
    else &0`;;

let TR_TENSOR_DIAGONAL_DECK_BUNDLE_EQ = prove
 (`!(Ix:I->bool) b (L:I->(R,K,D,S)tr_tensor_diagonal_deck) C x j.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_deck (b i) (L i))
     ==> tr_tensor_diagonal_bundle_value Ix (\i. tr_tensor_diagonal_deck_full (L i)) C x j =
         sum (cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (L i)) (x i)))
             (\c. tr_tensor_diagonal_cost_gate_coeff C j
                    (\d. isum Ix (\i. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_deck_knit (L i)) (c i) d)) *
                  real_of_int
                    (iproduct Ix (\i. tr_tensor_diagonal_deck_weight (L i) (x i) (c i))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_knit (b i) (tr_tensor_diagonal_deck_knit ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i)) /\
                   tr_tensor_diagonal_knit (b i) (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full (L i))) /\
                   tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full (L i)))
                     (tr_tensor_diagonal_deck_knit (L i)) FST`
  (LABEL_TAC "k") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_deck; TR_TENSOR_DIAGONAL_DECK_FULL; tr_tensor_diagonal_kit;
     TR_TENSOR_DIAGONAL_DECK_PROJ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_bundle_value] THEN
  MP_TAC(ISPECL [`Ix:I->bool`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i)) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i))) ((x:I->num->bool) i)`;
                 `\i:I. tr_tensor_diagonal_knit_proj_cfg (FST:R#S->R)`] TR_TENSOR_DIAGONAL_GRAMMAR_SUM_PI_FIBER) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE; TR_TENSOR_DIAGONAL_GPROJ_CFG_MAP];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `c:I->R->num` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_deck_weight] THEN
  MP_TAC(ISPECL [`Ix:I->bool`;
   `\i. {u | u IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i))) ((x:I->num->bool) i) /\
             tr_tensor_diagonal_knit_proj_cfg (FST:R#S->R) u = (c:I->R->num) i}`;
   `\i. tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_deck_full ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i))`]
   TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    USE_THEN "k" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`)) THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[int_isum; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `u:I->R#S->num` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_bundle_cost Ix (\i. tr_tensor_diagonal_deck_full ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i)) (u:I->R#S->num) =
                (\d. isum Ix (\i. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_deck_knit (L i)) ((c:I->R->num) i) d))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_bundle_cost; FUN_EQ_THM] THEN X_GEN_TAC `d:D` THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`) o check (fun th ->
      is_forall(concl th) && vfree_in `u:I->R#S->num` (concl th))) THEN
    REWRITE_TAC[tr_tensor_diagonal_knit_proj_cfg] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_KNIT_PROJ_COST_MAP THEN
    USE_THEN "k" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`)) THEN SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(u:I->R#S->num) i IN tr_tensor_diagonal_knit_cfg
                   (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,K,D,S)tr_tensor_diagonal_deck) i))) ((x:I->num->bool) i)` THEN
    SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_cost_gate_coeff] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO]);;
