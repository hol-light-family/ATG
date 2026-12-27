(* ========================================================================= *)
(* Holding: a body b holds a body c (beal_cone_proof_holds L X b c) when it  *)
(* absorbs a copy of it; the calculus of held taps (interchange of taps      *)
(* under side information, splitting of taps along coordinates).             *)
(*                                                                           *)
(* Encoding (as in Beal/beal_cone_tap.ml).                                   *)
(* - b holds c is beal_cone_body_add L X b c SUBSET b.                       *)
(* - Finite sums of bodies are beal_cone_body_sum L X J v over a finite set  *)
(*   J of any type; the sets of points are S, tt:real^2->bool with FINITE.   *)
(* - Tapped functions are f:idx->B, g:idx->C; hypotheses on them are         *)
(*   required on X only.                                                     *)
(* - BEAL_CONE_PROOF_TAPS_SPLIT: the family g is g:C->idx->D, with one value *)
(*   type D for all its members.                                             *)
(* - BEAL_CONE_PROOF_TAPS_CONGR is proved without typing hypotheses (the two *)
(*   views are the same term).                                               *)
(* - BEAL_CONE_PROOF_HOLDS_SWAP, _HOLDS_SWAP_TAP: g and g' have the same     *)
(*   value type.                                                             *)
(* Inputs: Beal/beal_cone_separation.ml (beal_cone_body_sep; through it      *)
(* Beal/beal_cone_tap.ml: taps, BEAL_CONE_BODY_VIEW_SUP, _VIEW_JOIN,         *)
(* _TAPS_UNION, _TAP_LE_TAPS, and Beal/beal_cone_body.ml: the monoid laws).  *)
(* The statements hold at the junk values too (X empty, J empty in           *)
(* BEAL_CONE_PROOF_TAPS_SPLIT).                                              *)
(* Proofs: BEAL_CONE_PROOF_HOLDS_IN_SUM takes the term out of the sum        *)
(* (BEAL_CONE_SEPARATION_SUM_DELETE of Beal/beal_cone_separation.ml) and     *)
(* applies BEAL_CONE_PROOF_HOLDS_RIGHT; BEAL_CONE_PROOF_HOLDS_SWAP and       *)
(* BEAL_CONE_PROOF_TAPS_SPLIT are equalities of views (RH_VIEW_EXT) under    *)
(* BEAL_CONE_BODY_VIEW_SUP and _VIEW_JOIN.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_separation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* b holds c, i.e. absorbs a copy *)
let beal_cone_proof_holds = new_definition
 `beal_cone_proof_holds (L:beal_pm) (X:idx->bool) (b:beal_body)
                        (c:beal_body) <=>
    beal_cone_body_add L X b c SUBSET b`;;

let BEAL_CONE_PROOF_HOLDS_EQ = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_proof_holds L X b c
        ==> beal_cone_body_add L X b c = b`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_LE_ADD]);;

let BEAL_CONE_PROOF_HOLDS_MONO = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_proof_holds L X b c /\ d SUBSET c
        ==> beal_cone_proof_holds L X b d`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_ADD_MONO;
    BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_PROOF_HOLDS_ADD = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_proof_holds L X b c /\ beal_cone_proof_holds L X b d
        ==> beal_cone_proof_holds L X b (beal_cone_body_add L X c d)`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_ADD_ASSOC;
    BEAL_CONE_PROOF_HOLDS_EQ]);;

let BEAL_CONE_PROOF_HOLDS_LEFT = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_proof_holds L X b c
        ==> beal_cone_proof_holds L X (beal_cone_body_add L X d b) c`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_ADD_ASSOC;
    BEAL_CONE_PROOF_HOLDS_EQ]);;

let BEAL_CONE_PROOF_HOLDS_RIGHT = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_proof_holds L X b c
        ==> beal_cone_proof_holds L X (beal_cone_body_add L X b d) c`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_LEFT; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_PROOF_HOLDS_COMAP = prove
 (`!(L:beal_pm) X Y b c f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ (!y. y IN Y ==> f y IN X) /\
        beal_cone_proof_holds L X b c
        ==> beal_cone_proof_holds L Y (beal_cone_body_comap L X Y b f)
                                      (beal_cone_body_comap L X Y c f)`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_COMAP_ADD;
    BEAL_CONE_PROOF_HOLDS_EQ]);;

let BEAL_CONE_PROOF_HOLDS_SHIFT = prove
 (`!(L:beal_pm) X b c p.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_proof_holds L X b c
        ==> beal_cone_proof_holds L X (beal_cone_body_shift L X b p)
                                      (beal_cone_body_shift L X c p)`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_ADD_SHIFT;
    BEAL_CONE_PROOF_HOLDS_EQ]);;

let BEAL_CONE_PROOF_HOLDS_IN_SUM = prove
 (`!(L:beal_pm) X (J:B->bool) v c i.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (v j)) /\ beal_cone_body L X c /\
        i IN J /\ beal_cone_proof_holds L X (v i) c
        ==> beal_cone_proof_holds L X (beal_cone_body_sum L X J v) c`,
  ASM_SIMP_TAC[BEAL_CONE_SEPARATION_SUM_DELETE; BEAL_CONE_PROOF_HOLDS_RIGHT;
    BEAL_CONE_BODY_SUM; FINITE_DELETE; IN_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* Held views and taps.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_HOLDS_VIEW = prove
 (`!(L:beal_pm) X V.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X
        ==> beal_cone_proof_holds L X (beal_cone_body_view L X V)
                                      (beal_cone_body_view L X V)`,
  SIMP_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_VIEW_ADD_SELF;
           SUBSET_REFL]);;

let BEAL_CONE_PROOF_HOLDS_TAP = prove
 (`!(L:beal_pm) X p (f:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_proof_holds L X (beal_cone_body_tap L X p f)
                                      (beal_cone_body_tap L X p f)`,
  SIMP_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_TAP_ADD_SELF; SUBSET_REFL]);;

let BEAL_CONE_PROOF_HOLDS_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_proof_holds L X (beal_cone_body_taps L X S f)
                                      (beal_cone_body_taps L X S f)`,
  SIMP_TAC[beal_cone_proof_holds; BEAL_CONE_BODY_TAPS_ADD_SELF; SUBSET_REFL]);;

let BEAL_CONE_PROOF_HOLDS_SEP = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_proof_holds L X b c /\
        beal_cone_body_sep L X c
        ==> beal_cone_body_sep L X b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_SEP_ADD_LEFT; BEAL_CONE_PROOF_HOLDS_EQ]);;

let BEAL_CONE_PROOF_HOLDS_AT_MEM = prove
 (`!(L:beal_pm) X b S (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        FINITE S /\ beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        p IN S
        ==> beal_cone_proof_holds L X b (beal_cone_body_tap L X p f)`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_MONO; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_TAP_LE_TAPS]);;

let BEAL_CONE_PROOF_HOLDS_UNION = prove
 (`!(L:beal_pm) X b S tt (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        FINITE S /\ FINITE tt /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X tt f)
        ==> beal_cone_proof_holds L X b
              (beal_cone_body_taps L X (S UNION tt) f)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_TAPS_UNION; BEAL_CONE_PROOF_HOLDS_ADD;
    BEAL_CONE_BODY_TAPS]);;

(* On-site interchange under side information *)
let BEAL_CONE_PROOF_HOLDS_SWAP = prove
 (`!(L:beal_pm) X b S (f:idx->B) (g:idx->C) (g':idx->C).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        FINITE S /\ beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        (!x y. x IN X /\ y IN X /\ f x = f y
               ==> (g x = g y <=> g' x = g' y))
        ==> beal_cone_body_add L X b (beal_cone_body_taps L X S g) =
            beal_cone_body_add L X b (beal_cone_body_taps L X S g')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:idx->C.
        beal_cone_body_add (L:beal_pm) X b (beal_cone_body_taps L X S h) =
        beal_cone_body_add L X b
          (beal_cone_body_view L X
             (rh_view_sup (rh_view_copies X S (f:idx->B))
                          (rh_view_copies X S h)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_SUP; RH_VIEW_REL_COPIES;
     beal_cone_body_taps; BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAPS;
     BEAL_CONE_PROOF_HOLDS_EQ];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES] THEN
    ASM_SMT_TAC[]]);;

let BEAL_CONE_PROOF_HOLDS_SWAP_TAP = prove
 (`!(L:beal_pm) X b p (f:idx->B) (g:idx->C) (g':idx->C).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_proof_holds L X b (beal_cone_body_tap L X p f) /\
        (!x y. x IN X /\ y IN X /\ f x = f y
               ==> (g x = g y <=> g' x = g' y))
        ==> beal_cone_body_add L X b (beal_cone_body_tap L X p g) =
            beal_cone_body_add L X b (beal_cone_body_tap L X p g')`,
  ASM_SMT_TAC[BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_PROOF_HOLDS_SWAP;
    FINITE_SING]);;

(* No typing hypothesis is needed *)
let BEAL_CONE_PROOF_TAPS_CONGR = prove
 (`!(L:beal_pm) X S (f:idx->B) (g:idx->C).
        (!x y. x IN X /\ y IN X ==> (f x = f y <=> g x = g y))
        ==> beal_cone_body_taps L X S f = beal_cone_body_taps L X S g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_taps; rh_view_copies; rh_view_mk] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[FUN_EQ_THM]);;

let BEAL_CONE_PROOF_TAPS_SPLIT = prove
 (`!(L:beal_pm) X S (f:idx->B) (J:C->bool) (g:C->idx->D).
        beal_cone_price_model L /\ FINITE X /\ FINITE S /\ FINITE J /\
        (!x y. x IN X /\ y IN X
               ==> (f x = f y <=> !i. i IN J ==> g i x = g i y))
        ==> beal_cone_body_taps L X S f =
            beal_cone_body_sum L X J (\i. beal_cone_body_taps L X S (g i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_body_taps;
    GSYM BEAL_CONE_BODY_VIEW_JOIN; RH_VIEW_REL_COPIES] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_PROOF_TAPS_INSERT = prove
 (`!(L:beal_pm) X p S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body_taps L X (p INSERT S) f =
            beal_cone_body_add L X (beal_cone_body_tap L X p f)
                                   (beal_cone_body_taps L X S f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^2) INSERT S = {p} UNION S` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS_UNION; FINITE_SING;
               BEAL_CONE_BODY_TAPS_SINGLETON]);;

type_invention_error := false;;
