// SPDX-License-Identifier: AGPL-3.0-or-later
//! The analyze route's peak heap per emitted package byte (QSL-3829). Its
//! own test target: `allocation-counter` installs a counting global
//! allocator in every binary that uses it, which would change the memory and
//! time of the size cells `size_route_matrix` runs.

use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::Setting;

#[path = "analyze_support.rs"]
mod analyze_support;

use analyze_support::{
    analyze_request_with_model, analyze_source, analyze_with_request_bound,
    compile_request_with_semantic_model, counter_model_with_links,
};

/// The peak heap of one admitted analyze run over the `links`-link
/// redefinition model, and the bytes of the package that unit emits.
fn redefinition_analyze_heap(links: u64) -> (u64, i64, u64) {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let model = counter_model_with_links(links, true);
    let source = analyze_source("");
    let compile = compile_request_with_semantic_model(
        directory.path(),
        &source,
        &serde_json::from_slice(&model).expect("model is JSON"),
    );
    let emit = [(Setting::EmitOutputBytes, 1_073_741_824)]
        .into_iter()
        .collect::<std::collections::BTreeMap<_, _>>();
    let package_bytes = command::compile(&fsl_command::command::CompileRequest {
        limits: Some(RunLimits::default()),
        overrides: RequestOverrides {
            limits: Some(&emit),
            ..RequestOverrides::default()
        },
        ..fsl_command::command::CompileRequest::new(&compile)
    })
    .unwrap_or_else(|error| panic!("the unit compiles: {:?}", error.cause))
    .package_bytes()
    .len();
    let path = analyze_request_with_model(directory.path(), &source, &model);
    let request_bytes = usize::try_from(std::fs::metadata(&path).expect("request metadata").len())
        .expect("request size fits usize");
    let mut result = None;
    let heap = allocation_counter::measure(|| {
        result = Some(analyze_with_request_bound(&path, request_bytes));
    });
    let result = result
        .expect("the run happened")
        .expect("the request is admitted");
    assert_eq!(
        result.value.as_value()["items"][0]["record"]["result"],
        "proved"
    );
    (
        heap.bytes_max,
        heap.bytes_current,
        u64::try_from(package_bytes).expect("package size fits u64"),
    )
}

/// An analyze run holds one strict read of its emitted package, so each
/// added package byte costs a bounded number of peak heap bytes. A second
/// strict read (about 9.7 more) fails this bound. It is the 1,000-link cell's
/// memory shape at a size that fits a shared host. Untagged: no acceptance
/// criterion states a memory bound.
#[test]
fn analyze_peak_heap_per_added_package_byte_holds_one_strict_read() {
    let (small_peak, small_live, small_package) = redefinition_analyze_heap(100);
    let (large_peak, large_live, large_package) = redefinition_analyze_heap(200);
    let small_peak_over_return = small_peak.saturating_sub(u64::try_from(small_live).unwrap_or(0));
    let large_peak_over_return = large_peak.saturating_sub(u64::try_from(large_live).unwrap_or(0));
    let per_byte = (large_peak - small_peak) as f64 / (large_package - small_package) as f64;
    eprintln!(
        "QSL4938 storage-measure route=analyze links=100 peak={small_peak} live_at_return={small_live} peak_over_return={small_peak_over_return} package={small_package} \
         links=200 peak={large_peak} live_at_return={large_live} peak_over_return={large_peak_over_return} package={large_package} per_byte={per_byte:.2} location=fsl-command/tests/it/analyze_heap.rs::analyze_peak_heap_per_added_package_byte_holds_one_strict_read"
    );
    assert!(
        per_byte <= 14.0,
        "{per_byte:.2} peak heap bytes per added package byte"
    );
}
