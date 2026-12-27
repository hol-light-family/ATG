(* ========================================================================= *)
(* A reindexing shortcut for pressure (RH_BOSE_LAW_AT_PRESS_YONEDA). Two     *)
(* systems over the same labels have equal pressure when, over a fixed       *)
(* bijection of their rows carrying one weight to the other, embeddings      *)
(* into arbitrary other systems correspond.                                  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_law.ml,                                     *)
(* RH/rh_pressure_bose_universal.ml).                                        *)
(*  - The Bose law at the scale t is the hypothesis                          *)
(*    rh_bose_law_at r k pr t.                                               *)
(*  - The systems TT and UU have the same labels:                            *)
(*    rh_bose_l UU = rh_bose_l TT. The bijection of their rows is            *)
(*    BIJ e (rh_bose_x TT) (rh_bose_x UU).                                   *)
(*  - The other systems are the valid systems VV with FINITE rows and the    *)
(*    labels of TT, with a map f of the rows of UU into those of VV,         *)
(*    injective on the rows of UU.                                           *)
(*  - The systems are valid with FINITE labels and rows, the weight w is     *)
(*    in rh_bose_weights k TT, and                                           *)
(*    rh_bose_weight_rename k (rh_bose_l TT) e w = v is a hypothesis.        *)
(*  - RH_BOSE_LAW_AT_..._FIELD are the eleven conjuncts of rh_bose_law_at    *)
(*    as theorems, RH_BOSE_YONEDA_..._CONG the renaming congruences.         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_universal.ml";;
needs "RH/rh_pressure_bose_law.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of the Bose law at a scale.                                 *)
(* ------------------------------------------------------------------------- *)

(* The eleven conjuncts of rh_bose_law_at as theorems, in the order of the   *)
(* definition: empty, comap, prod, added rows, mono, convex, shift,          *)
(* translate, affine lower, increment, wire.                                 *)

let [RH_BOSE_LAW_AT_EMPTY_FIELD; RH_BOSE_LAW_AT_COMAP_FIELD;
     RH_BOSE_LAW_AT_PROD_FIELD; RH_BOSE_LAW_AT_ADD_ROWS_FIELD;
     RH_BOSE_LAW_AT_MONO_FIELD; RH_BOSE_LAW_AT_CONVEX_FIELD;
     RH_BOSE_LAW_AT_SHIFT_FIELD; RH_BOSE_LAW_AT_TRANSLATE_FIELD;
     RH_BOSE_LAW_AT_AFFINE_FIELD; RH_BOSE_LAW_AT_INCREMENT_FIELD;
     RH_BOSE_LAW_AT_WIRE_FIELD] =
  let th = fst(EQ_IMP_RULE(SPEC_ALL rh_bose_law_at)) in
  map (fun c -> GEN_ALL(DISCH_ALL c)) (CONJUNCTS(UNDISCH th));;

(* ------------------------------------------------------------------------- *)
(* Renaming depends only on the variables that occur.                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_YONEDA_SIGNAL_RENAME_CONG = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (f:X->Y) g z.
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\
        (!x. x IN Xs ==> f x = g x)
        ==> rh_signal_rename r Ls f z = rh_signal_rename r Ls g z`,
  REWRITE_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES] THEN
  ASM_SMT_TAC[rh_signal_rename; RESTRICTION_EXTENSION; RH_BOSE_YONEDA_RENAME_CONG]);;

let RH_BOSE_YONEDA_WEIGHT_RENAME_CONG = prove
 (`!(k:B ring) (Ls:L->bool) (Xs:X->bool) (f:X->Y) g w.
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        (!x. x IN Xs ==> f x = g x)
        ==> rh_bose_weight_rename k Ls f w = rh_bose_weight_rename k Ls g w`,
  REWRITE_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM; POWSER_RING] THEN
  ASM_SMT_TAC[rh_bose_weight_rename; RESTRICTION_EXTENSION;
    RH_BOSE_YONEDA_RENAME_CONG]);;

let RH_BOSE_YONEDA_EMBEDS_CONG = prove
 (`!(r:A ring) TT UU f g.
        rh_bose r TT /\ (!x. x IN rh_bose_x TT ==> f x = g x)
        ==> (rh_bose_embeds r TT UU f <=> rh_bose_embeds r TT UU g)`,
  ASM_SMT_TAC[RH_BOSE_YONEDA_SIGNAL_RENAME_CONG; rh_bose; rh_bose_signals;
    rh_bose_embeds]);;

(* ------------------------------------------------------------------------- *)
(* The Yoneda trick.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_LAW_AT_PRESS_YONEDA = prove
 (`!(r:A ring) (k:B ring) pr t TT UU e w v.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_l UU = rh_bose_l TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE (rh_bose_x UU) /\
        BIJ e (rh_bose_x TT) (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_bose_weight_rename k (rh_bose_l TT) e w = v /\
        (!VV f.
            rh_bose r VV /\ FINITE (rh_bose_x VV) /\
            rh_bose_l VV = rh_bose_l TT /\
            (!y. y IN rh_bose_x UU ==> f y IN rh_bose_x VV) /\
            (!y y'. y IN rh_bose_x UU /\ y' IN rh_bose_x UU /\ f y = f y'
                    ==> y = y')
            ==> (rh_bose_embeds r TT VV (f o e) <=>
                 rh_bose_embeds r UU VV f))
        ==> rh_bose_press k TT pr t w = rh_bose_press k UU pr t v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j /\ k ==> l <=>
                    j ==> a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ k ==> l`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_LAW_AT_MONO_FIELD) THEN
  GEN_REWRITE_TAC I [GSYM LIB_EREAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[I_THM; I_O_ID; RH_BOSE_EMBEDS_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:idx->idx`; `rh_bose_x (TT:(A)rh_bose)`;
                 `rh_bose_x (UU:(A)rh_bose)`] BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_bose_embeds (r:A ring) UU TT g` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`TT:(A)rh_bose`; `g:idx->idx`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `TT:(A)rh_bose`;
                   `(g:idx->idx) o (e:idx->idx)`; `I:idx->idx`]
                  RH_BOSE_YONEDA_EMBEDS_CONG) THEN
    ASM_SIMP_TAC[o_THM; I_THM; RH_BOSE_EMBEDS_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) w IN
    ring_carrier (rh_bose_weights k (UU:(A)rh_bose))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; RH_BOSE_YONEDA_WEIGHT_RENAME_IN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`UU:(A)rh_bose`; `TT:(A)rh_bose`; `g:idx->idx`;
     `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) w`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `e:idx->idx`; `g:idx->idx`; `w:idx->(idx->num)->B`]
         RH_BOSE_WEIGHT_RENAME_RENAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM rh_bose_weights]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_YONEDA_WEIGHT_RENAME_CONG; o_THM; I_THM; rh_bose_weights;
    RH_BOSE_WEIGHT_RENAME_ID]);;

let RH_BOSE_LAW_AT_PRESS_YONEDA_ID = prove
 (`!(r:A ring) (k:B ring) pr t TT UU w.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ rh_bose r UU /\
        rh_bose_l UU = rh_bose_l TT /\ rh_bose_x UU = rh_bose_x TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!VV f.
            rh_bose r VV /\ FINITE (rh_bose_x VV) /\
            rh_bose_l VV = rh_bose_l TT /\
            (!x. x IN rh_bose_x TT ==> f x IN rh_bose_x VV) /\
            (!x x'. x IN rh_bose_x TT /\ x' IN rh_bose_x TT /\ f x = f x'
                    ==> x = x')
            ==> (rh_bose_embeds r TT VV f <=> rh_bose_embeds r UU VV f))
        ==> rh_bose_press k TT pr t w = rh_bose_press k UU pr t w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `I:idx->idx`] THEN
  ASM_REWRITE_TAC[I_O_ID; BIJ; INJ; SURJ; I_THM] THEN
  ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME_ID; rh_bose_weights]);;
