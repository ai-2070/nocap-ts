# Security

The most serious bug nocap-ts can have is a **false `proved`**: a law reported as
proved that is false when the code runs. Treat any such case as a security
problem, along with anything that lets checked files run code or reach the file
system beyond the imports `nocap-ts check` loads.

## Reporting

Report it privately: on the repository's **Security** tab, choose **Report a
vulnerability**. Please do not open a public issue first.

Include the smallest law and proof files that show the problem, and the output of
`nocap-ts version`.

A law that is true but cannot be proved, or code reported as `unsupported`, is an
ordinary bug: open an issue.

## Supported versions

Fixes go into the latest release. What the kernel trusts, and its known limits,
are listed in the [README](README.md#what-is-trusted).
