# Captured corpus subject inputs

`cohort-c/` preserves the original requests, sources, external model and stdout
from the recorded producer. Its SHA256SUMS remains unchanged. The archive's
SHA256 is `3cb98eccaad2afb2d19481c76529999f8de861a8e9f954fd4f6a8b41a1e3499c`.

The test stages the exact external model bytes at
`plan-counter.semantic-ir.json` and changes only the RUN021 request's model
file path to that listed relative path, retaining its authored identity and
every other request member. This is an explicit qualification staging map;
the original captured request and expected output bytes are unchanged.

`monitor/ORIGIN.json` records the independently captured fixed-command batch
producer. That sample is RUN011's reversed-endpoint record-local refusal, not
RUN004's separate covered-watermark input. It exercises the shared complete
batch comparison contract. Neither fixture publishes a conformance vector.
