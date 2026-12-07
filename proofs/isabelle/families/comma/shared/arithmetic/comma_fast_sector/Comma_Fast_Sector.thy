theory Comma_Fast_Sector
  imports Comma_Closed_Near.Comma_Closed_Near
begin

text \<open>The compiled sector projection uses checked short arithmetic and the closed
Near run to retain its exact endpoint and ordered local control.\<close>

lemma comma_near_residual_count_eval:
  "comma_near_residual_count k f d b =
    (if k=0 then (0,b) else
      let a=10*d+f in
        if a\<le>b then
          case comma_near_residual_count (k-1) f ((d+f) mod 10) (b-a) of
            (j,u) \<Rightarrow> (Suc j,u)
        else (0,b))"
  by (cases k) (simp_all cong: prod.case_cong if_cong)

fun comma_fast_step :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_move" where
  "comma_fast_step r (Comma_Entry f d x) =
    (if f<1 \<or> 9<f \<or> 98<x then Comma_Invalid
     else Comma_Next (Comma_Near f d (comma_finite_headroom_fast f r d x)))"
| "comma_fast_step r (Comma_Near f delta h) =
    (if f<1 \<or> 9<f \<or> h=0 \<or> 540<h then Comma_Invalid
     else let d=(10-h mod 10) mod 10 in
       if f<9 then let low=10*d+f in
         if low+1<h then Comma_Next (Comma_Near f delta (h-low))
         else if h=low+1 then Comma_Fork (f+1) delta
         else Comma_Next (Comma_Entry (f+1) delta (low+1-h))
       else if 10*d+9<h then Comma_Next (Comma_Near 9 delta (h-(10*d+9)))
         else if h\<le>10*d+1 then Comma_Next (Comma_Entry 1 (Suc delta) (10*d+1-h))
         else Comma_Landmine delta)"

lemma comma_fast_step_correct:
  "comma_fast_step r source = comma_finite_step r source"
proof (cases source)
  case (Comma_Entry f d x)
  show ?thesis
  proof (cases "f<1 \<or> 9<f \<or> 98<x")
    case True
    then show ?thesis
      by (auto simp: Comma_Entry comma_finite_step_def comma_weighted_step_def)
  next
    case False
    then have f: "1\<le>f" "f\<le>9" by auto
    have positive: "comma_finite_period f (x mod 10)\<noteq>0"
      using comma_finite_period_in_catalog[rule_format, of f "x mod 10"] f
      by (auto simp: comma_cycle_displacements_def)
    show ?thesis using False positive comma_finite_headroom_fast_correct[OF f]
      by (simp add: Comma_Entry comma_finite_step_def comma_weighted_step_def Let_def)
  qed
next
  case (Comma_Near f d h)
  then show ?thesis by (simp add: comma_near_control_formula Let_def)
qed

fun comma_fast_sector :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> nat \<times> comma_finite_position" where
  "comma_fast_sector r (Comma_Near f d h) =
    (case comma_near_closed_germ f h of (n,t) \<Rightarrow> (n,Comma_Near f d t))"
| "comma_fast_sector r (Comma_Entry f d x) =
    (case comma_fast_step (r mod 924) (Comma_Entry f d x) of
       Comma_Next (Comma_Near g e h) \<Rightarrow>
         (case comma_near_closed_germ g h of (n,t) \<Rightarrow> (Suc n,Comma_Near g e t))
     | _ \<Rightarrow> (0,Comma_Entry f d x))"

text \<open>The control consumer demands only the sector endpoint. This
projection retains the original sector semantics and never changes its arithmetic.\<close>
fun comma_fast_sector_target :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_position" where
  "comma_fast_sector_target r (Comma_Near f d h)=
    Comma_Near f d (snd (comma_near_closed_germ f h))"
| "comma_fast_sector_target r (Comma_Entry f d x)=
    (case comma_fast_step (r mod 924) (Comma_Entry f d x) of
       Comma_Next (Comma_Near g e h) \<Rightarrow>
         Comma_Near g e (snd (comma_near_closed_germ g h))
     | _ \<Rightarrow> Comma_Entry f d x)"

lemma comma_fast_sector_target_correct:
  "comma_fast_sector_target r source=snd (comma_fast_sector r source)"
  by (cases source)
    (auto split: comma_finite_move.splits comma_finite_position.splits prod.splits)

lemma comma_fast_sector_refines:
  assumes valid: "comma_round_admitted source"
  shows "comma_fast_sector r source = comma_sector_control r source"
proof (cases source)
  case (Comma_Near f d h)
  have germ: "comma_near_closed_germ f h=comma_near_germ f h"
    using valid by (intro comma_near_closed_germ_correct) (simp_all add: Comma_Near)
  show ?thesis by (simp add: Comma_Near germ comma_sector_control_evaluation)
next
  case (Comma_Entry f d x)
  have f: "1\<le>f" "f\<le>9" and x: "x\<le>98"
    using valid by (simp_all add: Comma_Entry)
  let ?h = "comma_finite_headroom f (r mod 924) d x"
  have positive: "comma_finite_period f (x mod 10)\<noteq>0"
    using comma_finite_period_in_catalog[rule_format, of f "x mod 10"] f
    by (auto simp: comma_cycle_displacements_def)
  have move: "comma_finite_step (r mod 924) (Comma_Entry f d x)=
    Comma_Next (Comma_Near f d ?h)"
    using f x positive by (simp add: comma_finite_step_def comma_weighted_step_def Let_def)
  have near: "comma_round_admitted (Comma_Near f d ?h)"
    by (rule comma_round_next_admitted[OF _ move]) (use valid Comma_Entry in simp)
  have germ: "comma_near_closed_germ f ?h=comma_near_germ f ?h"
    by (rule comma_near_closed_germ_correct) (use near in simp_all)
  show ?thesis
    by (simp only: Comma_Entry comma_fast_sector.simps comma_fast_step_correct move
      comma_finite_move.case comma_finite_position.case germ
      comma_sector_control_evaluation Let_def)
qed

lemma comma_sector_control_admitted:
  assumes valid: "comma_round_admitted source"
    and sector: "comma_sector_control r source=(n,t)"
  shows "comma_round_admitted t"
proof -
  obtain a b entry units where germ: "comma_sector_germ r source=(a,b,entry,units)"
    by (cases "comma_sector_germ r source") auto
  have fields: "a=n" "b=t"
    using sector by (simp_all add: comma_sector_control_def germ)
  have weighted: "comma_round_weighted_prefix 0 r n source t
    (comma_sector_weight 0 entry units)"
    using comma_sector_germ_weighted[OF germ, of 0] fields by simp
  have prefix: "comma_round_prefix_steps n r source t"
    using weighted comma_round_weighted_prefix_erasure[of n r source t 0] by blast
  show ?thesis by (rule comma_round_prefix_admitted[OF prefix valid])
qed

ML \<open>
  val checked = @{thms comma_fast_step_correct comma_fast_sector_target_correct
    comma_fast_sector_refines comma_sector_control_admitted};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Fast sector refinement depends on an oracle or skipped proof";
\<close>
end
