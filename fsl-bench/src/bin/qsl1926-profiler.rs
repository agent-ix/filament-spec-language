// Temporary QSL-1926 heap-profile driver. Remove after profiling.
use std::io::{self, Write};

fn main() {
    let mode = std::env::args().nth(1).expect("parse or check");
    match mode.as_str() {
        "parse" => {
            let text = fsl_bench::parse::volume_source(200_000);
            let limits = fsl_cst::Limits::default()
                .with_source_bytes(usize::MAX)
                .with_tokens(usize::MAX)
                .with_nodes(usize::MAX);
            let parsed = fsl_bench::parse::parse_with(&text, limits).expect("parse workload");
            println!(
                "READY mode=parse pid={} bytes={} tokens={} nodes={}",
                std::process::id(),
                text.len(),
                parsed.cst().tokens().len(),
                parsed.cst().nodes().len()
            );
            let _ = io::stdout().flush();
            std::thread::sleep(std::time::Duration::from_secs(180));
            std::hint::black_box((&text, &parsed));
        }
        "check" => {
            let declarations = fsl_bench::check::call_chain(8_000);
            let checked = fsl_bench::check::check(declarations).expect("check workload");
            let nodes = checked.semantic_graph().nodes().count();
            println!(
                "READY mode=check pid={} functions=8000 graph_nodes={nodes}",
                std::process::id()
            );
            let _ = io::stdout().flush();
            std::thread::sleep(std::time::Duration::from_secs(180));
            std::hint::black_box(&checked);
        }
        _ => panic!("expected parse or check"),
    }
}
