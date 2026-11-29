theory Comma_Symbolic_Entry_Filter_Sound
  imports Comma_Symbolic_Future_Physical.Comma_Symbolic_Future_Physical
    Comma_Source_Guarded_Join.Comma_Source_Dyadic_Levels
begin

text \<open>Physical entry filtering is conditional on source-issued typed
stops, their unique writer terminal receipts, and the exact physical Future
receipt. In particular no finite filter, candidate row, or live class is
asserted by this theory.\<close>

context comma_symbolic_future_source
begin

theorem comma_entry_fork_open_iff:
  fixes physical :: "'b \<Rightarrow> nat"
  assumes offset: "x \<le> 90"
    and stop: "comma_guarded_source_action 5 (comma_offset_orbit x) 5 =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
    and unique: "comma_unique_literal_path duration (100000+x) terminal_value"
    and sector: "comma_sector sector (5+n) terminal_value"
    and ordered: "comma_large_children sector (5+n) terminal_value =
      [comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n),
       comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n)]"
    and north: "admitted north" "physical north = comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n)"
    and zero: "admitted zero" "physical zero = comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n)"
    and physical_receipt: "\<And>q. admitted q \<Longrightarrow>
      \<exists>weight terminal. comma_unique_literal_path weight (physical q) terminal \<and>
        (\<forall>v. comma_child terminal v \<longleftrightarrow>
          (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> v = physical r))"
  shows "comma_literal_unbounded (100000+x) \<longleftrightarrow>
    class_of north \<in> live \<or> class_of zero \<in> live"
proof -
  have exponent: "2 \<le> 5+n" by simp
  have children: "comma_child terminal_value v \<longleftrightarrow> v = physical north \<or> v = physical zero" for v
    using comma_large_children_complete[OF sector exponent, of v] ordered north(2) zero(2) by simp
  have north_live: "class_of north \<in> live \<longleftrightarrow> comma_literal_unbounded (physical north)"
    by (rule physical_live_iff_literal_unbounded[OF physical_receipt north(1)])
  have zero_live: "class_of zero \<in> live \<longleftrightarrow> comma_literal_unbounded (physical zero)"
    by (rule physical_live_iff_literal_unbounded[OF physical_receipt zero(1)])
  have terminal: "comma_literal_unbounded (100000+x) \<longleftrightarrow> comma_literal_unbounded terminal_value"
    by (rule comma_unique_literal_path_unbounded[OF unique])
  show ?thesis
  proof
    assume "comma_literal_unbounded (100000+x)"
    then have "comma_literal_unbounded terminal_value" using terminal by simp
    then obtain v where edge: "comma_child terminal_value v" and live_v: "comma_literal_unbounded v"
      using comma_literal_unbounded_has_child by blast
    show "class_of north \<in> live \<or> class_of zero \<in> live"
      using children[of v] edge live_v north_live zero_live by blast
  next
    assume "class_of north \<in> live \<or> class_of zero \<in> live"
    then obtain v where v: "v = physical north \<or> v = physical zero" and live_v: "comma_literal_unbounded v"
      using north_live zero_live by blast
    have edge: "comma_child terminal_value v" using children[of v] v by simp
    have one: "comma_literal_path 1 terminal_value v"
      using edge by (auto intro: comma_literal_path.intros)
    have "comma_literal_unbounded terminal_value"
      by (rule comma_literal_unbounded_prefix[OF one live_v])
    then show "comma_literal_unbounded (100000+x)" using terminal by simp
  qed
qed

lemma comma_entry_landmine_not_open:
  assumes stop: "comma_guarded_source_action 5 (comma_offset_orbit x) 5 =
      Comma_Guarded_Stop n Comma_Terminal_Landmine"
    and unique: "comma_unique_literal_path duration (100000+x) terminal_value"
    and no_child: "\<nexists>v. comma_child terminal_value v"
  shows "\<not> comma_literal_unbounded (100000+x)"
proof
  assume "comma_literal_unbounded (100000+x)"
  then have "comma_literal_unbounded terminal_value"
    using comma_unique_literal_path_unbounded[OF unique] by simp
  then obtain v where child: "comma_child terminal_value v"
    using comma_literal_unbounded_has_child by blast
  have exists_child: "\<exists>v. comma_child terminal_value v"
    by (rule exI[of _ v], rule child)
  show False by (rule notE[OF no_child exists_child])
qed

text \<open>The finite classifier below is an explicit premise: it must be
proved from the actual 91 entry sources and checked Future classes before the
global-root theorem can consume this result.\<close>

theorem comma_entry_filter_from_checked_stops:
  fixes physical :: "'b \<Rightarrow> nat"
  assumes physical_receipt: "\<And>q. admitted q \<Longrightarrow>
      \<exists>weight terminal. comma_unique_literal_path weight (physical q) terminal \<and>
        (\<forall>v. comma_child terminal v \<longleftrightarrow>
          (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> v = physical r))"
    and stops: "\<And>x. x \<le> 90 \<Longrightarrow> \<exists>n last_stop.
      comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n last_stop"
    and fork_data: "\<And>x n a. x \<le> 90 \<Longrightarrow>
      comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n (Comma_Terminal_Fork a) \<Longrightarrow>
      \<exists>duration terminal_value sector north zero.
        comma_unique_literal_path duration (100000+x) terminal_value \<and>
        comma_sector sector (5+n) terminal_value \<and>
        comma_large_children sector (5+n) terminal_value =
          [comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n),
           comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n)] \<and>
        admitted north \<and> physical north = comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n) \<and>
        admitted zero \<and> physical zero = comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n) \<and>
        ((class_of north \<in> live \<or> class_of zero \<in> live) \<longrightarrow> x=3 \<or> x=34 \<or> x=75)"
    and landmine_data: "\<And>x n. x \<le> 90 \<Longrightarrow>
      comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n Comma_Terminal_Landmine \<Longrightarrow>
      \<exists>duration terminal_value. comma_unique_literal_path duration (100000+x) terminal_value \<and>
        (\<nexists>v. comma_child terminal_value v)"
  shows "x \<le> 90 \<Longrightarrow> comma_literal_unbounded (100000+x) \<Longrightarrow> x=3 \<or> x=34 \<or> x=75"
proof -
  assume offset: "x \<le> 90" and unbounded: "comma_literal_unbounded (100000+x)"
  obtain n last_stop where stop:
    "comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n last_stop"
    using stops[OF offset] by blast
  show "x=3 \<or> x=34 \<or> x=75"
  proof (cases last_stop)
    case (Comma_Terminal_Fork a)
    have typed: "comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
      using stop by (simp only: Comma_Terminal_Fork)
    obtain duration terminal_value sector north zero where
      unique: "comma_unique_literal_path duration (100000+x) terminal_value"
      and sector: "comma_sector sector (5+n) terminal_value"
      and ordered: "comma_large_children sector (5+n) terminal_value =
        [comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n),
         comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n)]"
      and north: "admitted north" "physical north = comma_boundary_value (Comma_N,a,(5+n) mod 924) (5+n)"
      and zero: "admitted zero" "physical zero = comma_boundary_value (Comma_Z,a,(5+n) mod 924) (5+n)"
      and allowed: "(class_of north \<in> live \<or> class_of zero \<in> live) \<longrightarrow> x=3 \<or> x=34 \<or> x=75"
      using fork_data[OF offset typed] by blast
    have open_child: "class_of north \<in> live \<or> class_of zero \<in> live"
      using comma_entry_fork_open_iff[OF offset typed unique sector ordered north zero physical_receipt] unbounded by blast
    show ?thesis using allowed open_child by blast
  next
    case Comma_Terminal_Landmine
    have typed: "comma_guarded_source_action 5 (comma_offset_orbit x) 5 = Comma_Guarded_Stop n Comma_Terminal_Landmine"
      using stop by (simp only: Comma_Terminal_Landmine)
    obtain duration terminal_value where unique: "comma_unique_literal_path duration (100000+x) terminal_value"
      and no_child: "\<nexists>v. comma_child terminal_value v"
      using landmine_data[OF offset typed] by blast
    have "\<not> comma_literal_unbounded (100000+x)"
      by (rule comma_entry_landmine_not_open[OF typed unique no_child])
    with unbounded show ?thesis by contradiction
  qed
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_source.comma_entry_fork_open_iff
    comma_symbolic_future_source.comma_entry_landmine_not_open
    comma_symbolic_future_source.comma_entry_filter_from_checked_stops};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Entry filter soundness"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in entry filter";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped entry filter proof" else ();
\<close>

end
