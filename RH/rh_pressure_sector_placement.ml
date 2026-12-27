(* ========================================================================= *)
(* Placement of the degree legs. Translation invariance (for at most one     *)
(* label) and joint convexity in the row and tap sites follow sectorwise,    *)
(* the placements of the classical label information being fixed.            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_basic.ml,                                 *)
(* RH/rh_pressure_sector_presentation.ml, RH/rh_price_view_convex.ml).       *)
(*  - A plane price is the predicate rh_plane_price k v P on the value       *)
(*    function P. RH_GRADED_PRESSURE_TRANSLATE and RH_GRADED_PRESSURE_CONVEX *)
(*    are the translate and convex laws of rh_graded_laws                    *)
(*    (RH/rh_pressure_sector_law.ml) with rh_plane_price k v P: at most      *)
(*    one label is !l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==>      *)
(*    l = l', the array with the translated row and tap sites is the         *)
(*    explicit RhGraded term, the coefficients of the three arrays are       *)
(*    equal on the labels and degrees, with equal row and tap sets, and a    *)
(*    real s times an extended real is lib_ereal_cmul s.                     *)
(*  - Internal: RH_GRADED_PLACEMENT_... (maps of sector views along site     *)
(*    maps, RH_GRADED_PLACEMENT_SECTOR_VIEW; the view with paired sites,     *)
(*    RH_GRADED_PLACEMENT_PAIR_VIEW).                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_defs.ml";;
needs "RH/rh_pressure_sector_basic.ml";;
needs "RH/rh_pressure_sector_presentation.ml";;
needs "RH/rh_price_view_convex.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_PLACEMENT_MAP_SUBSINGLETON = prove
 (`!(V:(real^2)view) (f:real^2->real^2).
        (!x y. x IN rh_view_carrier V /\ y IN rh_view_carrier V ==> x = y)
        ==> rh_view_map V f = V`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_GRADED_PLACEMENT_MAP_PLACE = prove
 (`!(J:idx->bool) loc (f:real^2->real^2).
        FINITE J
        ==> rh_view_map (rh_graded_place J loc) f =
            rh_graded_place J (\j. f (loc j))`,
  SIMP_TAC[rh_graded_place; RH_VIEW_MAP_PI; RH_VIEW_MAP_ATOM]);;

let RH_GRADED_PLACEMENT_SECTOR_VIEW = prove
 (`!(a:(A)rh_graded) (b:(A)rh_graded) (f:real^2->real^2) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        rh_graded_x b = rh_graded_x a /\ rh_graded_i b = rh_graded_i a /\
        rh_view_map (rh_view_center (rh_graded_label a)) f =
          rh_view_center (rh_graded_label b) /\
        rh_graded_row b = (\x. f (rh_graded_row a x)) /\
        rh_graded_tap b = (\i. f (rh_graded_tap a i))
        ==> rh_view_map (rh_graded_sector_view a n d) f =
            rh_graded_sector_view b n d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_sector_view; rh_graded_degree_view; RH_VIEW_MAP_PROD; RH_VIEW_MAP_POW;
    GSYM RH_VIEW_COMAP_MAP; RH_GRADED_PLACEMENT_MAP_PLACE]);;

let RH_GRADED_PLACEMENT_PROJ = prove
 (`!(L:(real^2)view) Xs rw Is tp (sc:(idx->num)#(idx->num)->real) (cf:idx->(idx->num)#(idx->num)->A).
        rh_graded_label (RhGraded L Xs rw Is tp sc cf) = L /\
        rh_graded_x (RhGraded L Xs rw Is tp sc cf) = Xs /\
        rh_graded_row (RhGraded L Xs rw Is tp sc cf) = rw /\
        rh_graded_i (RhGraded L Xs rw Is tp sc cf) = Is /\
        rh_graded_tap (RhGraded L Xs rw Is tp sc cf) = tp /\
        rh_graded_score (RhGraded L Xs rw Is tp sc cf) = sc /\
        rh_graded_coeff (RhGraded L Xs rw Is tp sc cf) = cf /\
        rh_graded_l (RhGraded L Xs rw Is tp sc cf) = rh_view_carrier L /\
        rh_graded_degrees (RhGraded L Xs rw Is tp sc cf) = rh_graded_degs Xs Is`,
  REWRITE_TAC[rh_graded_label; rh_graded_x; rh_graded_row; rh_graded_i;
              rh_graded_tap; rh_graded_score; rh_graded_coeff; rh_graded_l;
              rh_graded_degrees]);;

let RH_GRADED_PLACEMENT_BIJ_I = prove
 (`!s:A->bool. BIJ I s s`,
  REWRITE_TAC[BIJ; INJ; SURJ; I_THM] THEN MESON_TAC[]);;

let RH_GRADED_PLACEMENT_SECTOR_IN = prove
 (`!(k:A ring) a n d z. rh_graded_sector k a n d z IN ring_carrier k`,
  REWRITE_TAC[rh_graded_sector; RING_PRODUCT]);;

let RH_GRADED_PRESSURE_TRANSLATE = prove
 (`!(k:A ring) v P a c.
        rh_plane_price k v P /\ rh_graded k a /\
        (!l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==> l = l')
        ==> rh_graded_pressure k
              (RhGraded (rh_graded_label a) (rh_graded_x a)
                 (\x. rh_graded_row a x + c) (rh_graded_i a)
                 (\i. rh_graded_tap a i + c) (rh_graded_score a)
                 (rh_graded_coeff a)) P =
            rh_graded_pressure k a P`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_EQ_OF_COST_EQ THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)`] THEN
  ASM_REWRITE_TAC[RH_GRADED_PLACEMENT_PROJ; I_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_graded]) THEN
  ASM_REWRITE_TAC[rh_graded; RH_GRADED_PLACEMENT_PROJ; GSYM rh_graded_l;
                  GSYM rh_graded_degrees; RH_GRADED_PLACEMENT_BIJ_I] THEN
  ASM_REWRITE_TAC[rh_graded_degrees] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_graded_cost] THEN
  SUBGOAL_THEN
   `rh_graded_sector (k:A ring)
      (RhGraded (rh_graded_label a) (rh_graded_x a) (\x. rh_graded_row a x + c)
         (rh_graded_i a) (\i. rh_graded_tap a i + c) (rh_graded_score a)
         (rh_graded_coeff a)) n d =
    rh_graded_sector k a n d` SUBST1_TAC THENL
   [REWRITE_TAC[rh_graded_sector; rh_graded_decode;
                RH_GRADED_PLACEMENT_PROJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:(A)rh_graded`;
                 `RhGraded (rh_graded_label a) (rh_graded_x a)
                    (\x. rh_graded_row a x + c) (rh_graded_i a)
                    (\i. rh_graded_tap (a:(A)rh_graded) i + c) (rh_graded_score a)
                    (rh_graded_coeff a)`;
                 `\x:real^2. x + c`; `n:num`; `d:(idx->num)#(idx->num)`]
         RH_GRADED_PLACEMENT_SECTOR_VIEW) THEN
  ASM_REWRITE_TAC[RH_GRADED_PLACEMENT_PROJ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RH_GRADED_PLACEMENT_MAP_SUBSINGLETON THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; GSYM rh_graded_l];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_PRICE_COST_TRANSLATION THEN EXISTS_TAC `v:A->real` THEN
  ASM_SMT_TAC[RH_GRADED_PLACEMENT_SECTOR_IN; RH_GRADED_SECTOR_VIEW_FINITE; rh_graded_degrees]);;

let RH_GRADED_PLACEMENT_PLACE_CONGR = prove
 (`!(J:idx->bool) f g.
        FINITE J /\ (!j. j IN J ==> f j = g j)
        ==> rh_graded_place J f = rh_graded_place J g`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_GRADED_PLACE_REL]);;

let RH_GRADED_PLACEMENT_PAIR_VIEW = prove
 (`!(e:(A)rh_graded) L X Is ra rb ta tb n d (h:real^2#real^2->real^2).
        FINITE X /\ FINITE Is /\
        rh_graded_x e = X /\ rh_graded_i e = Is /\
        rh_view_center (rh_graded_label e) = rh_view_map L (\z. h (z,z)) /\
        (!j. j IN X ==> rh_graded_row e j = h (ra j,rb j)) /\
        (!j. j IN Is ==> rh_graded_tap e j = h (ta j,tb j))
        ==> rh_view_map
              (rh_view_prod (rh_view_pow (rh_view_map L (\z:real^2. (z,z))) n)
                 (rh_view_comap (rh_graded_word_codes X Is n d)
                    (rh_view_pow
                       (rh_view_prod
                          (rh_view_pi X (\j. rh_view_atom (ra j,rb j) (IMAGE Ixn (:num))))
                          (rh_view_pi Is (\j. rh_view_atom (ta j,tb j) (IMAGE Ixn (:num)))))
                       n) (\c. c)))
              h =
            rh_graded_sector_view e n d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_sector_view; rh_graded_degree_view; RH_VIEW_MAP_PROD; RH_VIEW_MAP_POW;
    GSYM RH_VIEW_COMAP_MAP; RH_VIEW_MAP_MAP; RH_VIEW_MAP_PI; RH_VIEW_MAP_ATOM;
    GSYM rh_graded_place] THEN
  ASM_SMT_TAC[RH_GRADED_PLACEMENT_PLACE_CONGR]);;

let RH_GRADED_PRESSURE_CONVEX = prove
 (`!(k:A ring) v P a b c s t.
       rh_plane_price k v P /\
       rh_graded k a /\ rh_graded k b /\ rh_graded k c /\
       rh_graded_label c = rh_graded_label a /\
       rh_graded_label c = rh_graded_label b /\
       rh_graded_x a = rh_graded_x c /\ rh_graded_x b = rh_graded_x c /\
       rh_graded_i a = rh_graded_i c /\ rh_graded_i b = rh_graded_i c /\
       (!l d. l IN rh_graded_l c /\ d IN rh_graded_degrees c
              ==> rh_graded_coeff c l d = rh_graded_coeff a l d /\
                  rh_graded_coeff c l d = rh_graded_coeff b l d) /\
       &0 <= s /\ &0 <= t /\ s + t = &1 /\
       (!x. x IN rh_graded_x c
            ==> rh_graded_row c x = s % rh_graded_row a x + t % rh_graded_row b x) /\
       (!i. i IN rh_graded_i c
            ==> rh_graded_tap c i = s % rh_graded_tap a i + t % rh_graded_tap b i) /\
       (!d. d IN rh_graded_degrees c
            ==> rh_graded_score c d <=
                s * rh_graded_score a d + t * rh_graded_score b d)
       ==> lib_ereal_le (rh_graded_pressure k c P)
             (lib_ereal_add (lib_ereal_cmul s (rh_graded_pressure k a P))
                            (lib_ereal_cmul t (rh_graded_pressure k b P)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_GRADED_PRESSURE_LE THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_GRADED_FINITE (ASSUME `rh_graded (k:A ring) c`)) THEN
  SUBGOAL_THEN `rh_graded_degrees (a:(A)rh_graded) = rh_graded_degrees (c:(A)rh_graded) /\
                rh_graded_degrees (b:(A)rh_graded) = rh_graded_degrees c /\
                rh_graded_l a = rh_graded_l c /\ rh_graded_l b = rh_graded_l c /\
                rh_graded_decode a = rh_graded_decode c /\
                rh_graded_decode b = rh_graded_decode c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; rh_graded_l; FUN_EQ_THM; rh_graded_decode];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n d) =
    rh_view_carrier (rh_graded_sector_view (c:(A)rh_graded) n d) /\
    rh_view_carrier (rh_graded_sector_view (b:(A)rh_graded) n d) =
    rh_view_carrier (rh_graded_sector_view (c:(A)rh_graded) n d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (rh_graded_sector_view (c:(A)rh_graded) n d)
        ==> rh_graded_sector (k:A ring) a n d z = rh_graded_sector k c n d z /\
            rh_graded_sector k b n d z = rh_graded_sector k c n d z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_graded_sector] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ; RH_GRADED_DECODE_IN; RH_GRADED_SECTOR_INDEX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_sector_nonzero (k:A ring) a n d /\ rh_graded_sector_nonzero k b n d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_sector_nonzero];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = rh_view_prod
          (rh_view_pow (rh_view_map (rh_view_center (rh_graded_label (c:(A)rh_graded)))
                         (\z:real^2. (z,z))) n)
          (rh_view_comap (rh_graded_word_codes (rh_graded_x c) (rh_graded_i c) n d)
             (rh_view_pow
                (rh_view_prod
                   (rh_view_pi (rh_graded_x c)
                      (\j. rh_view_atom (rh_graded_row (a:(A)rh_graded) j,
                                         rh_graded_row (b:(A)rh_graded) j)
                                        (IMAGE Ixn (:num))))
                   (rh_view_pi (rh_graded_i c)
                      (\j. rh_view_atom (rh_graded_tap a j,rh_graded_tap b j)
                                        (IMAGE Ixn (:num)))))
                n) (\c. c))` THEN
  SUBGOAL_THEN
   `rh_view_map V (FST:real^2#real^2->real^2) = rh_graded_sector_view (a:(A)rh_graded) n d /\
    rh_view_map V (SND:real^2#real^2->real^2) = rh_graded_sector_view (b:(A)rh_graded) n d /\
    rh_view_map V (\p:real^2#real^2. s % FST p + t % SND p) =
    rh_graded_sector_view (c:(A)rh_graded) n d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RH_GRADED_PLACEMENT_PAIR_VIEW THEN
    ASM_SIMP_TAC[VECTOR_ARITH `s % z + t % z:real^N = (s + t) % z`; VECTOR_MUL_LID] THEN
    ASM_SMT_TAC[RH_VIEW_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_view_carrier (V:(real^2#real^2)view))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_MAP; RH_GRADED_SECTOR_VIEW_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `V:(real^2#real^2)view`; `rh_graded_sector (k:A ring) c n d`]
         RH_PRICE_CONVEX_ON_COST) THEN
  ASM_REWRITE_TAC[RH_GRADED_PLACEMENT_SECTOR_IN] THEN
  DISCH_THEN(MP_TAC o SPECL [`FST:real^2#real^2->real^2`; `SND:real^2#real^2->real^2`;
                             `s:real`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_price_cost (k:A ring) P (rh_graded_sector_view (a:(A)rh_graded) n d)
      (rh_graded_sector k c n d) = rh_graded_cost k a P n d /\
    rh_price_cost (k:A ring) P (rh_graded_sector_view (b:(A)rh_graded) n d)
      (rh_graded_sector k c n d) = rh_graded_cost k b P n d`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[rh_graded_cost; RH_PRICE_VIEW_API_COST_CONGR];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_graded_cost] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_graded_rate (k:A ring) c P n d <=
    s * rh_graded_rate k a P n d + t * rh_graded_rate k b P n d`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_rate; REAL_LE_RDIV_EQ; REAL_ARITH `s * x / n + t * y / n = (s * x + t *
      y) / n`; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_OF_NUM_LT] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (lib_ereal_cmul s (lib_ereal (rh_graded_rate (k:A
    ring) a P n d))) (lib_ereal_cmul t (lib_ereal (rh_graded_rate k b P n d)))` THEN
  ASM_SIMP_TAC[lib_ereal_cmul; lib_ereal_add; lib_ereal_le; LIB_EREAL_LE_ADD2; LIB_EREAL_LE_CMUL;
    RH_GRADED_RATE_LE_PRESSURE]);;
