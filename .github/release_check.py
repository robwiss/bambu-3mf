#!/usr/bin/env python3
"""Open a GitHub issue when Bambu Studio has a release newer than the newest version bambu3mf is tested on.

Run weekly by .github/workflows/release-check.yml. Needs GITHUB_TOKEN (issues: write) and GITHUB_REPOSITORY
(owner/name). One issue per release: a release that already has an issue (open or closed) is not reported again.
--dry-run prints the issue instead of opening it.
"""
import argparse
import json
import os
import subprocess
import sys
from urllib.request import Request, urlopen

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "scripts", "bambu3mf.py")
sys.path.insert(0, os.path.dirname(SCRIPT))
import bambu3mf  # noqa: E402

MAX_REPORT = 50000  # GitHub caps an issue body at 65536 characters


def github(path, data=None):
    req = Request("https://api.github.com/" + path, data=json.dumps(data).encode() if data is not None else None,
                  headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"], "User-Agent": "bambu3mf",
                           "Accept": "application/vnd.github+json"})
    return json.loads(urlopen(req, timeout=30).read())


def issue_titles(repo):
    """Titles of every issue in the repo, open and closed (pull requests excluded)."""
    titles, page = [], 1
    while True:
        batch = github("repos/%s/issues?state=all&per_page=100&page=%d" % (repo, page))
        titles += [i["title"] for i in batch if "pull_request" not in i]
        if len(batch) < 100:
            return titles
        page += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true", help="print the issue instead of opening it")
    args = ap.parse_args()
    v = bambu3mf.version_str
    tested = bambu3mf.newest_tested()
    newer = [r for r in bambu3mf.bambu_releases() if r[0] > tested]
    if not newer:
        print("no Bambu Studio release newer than the newest tested %s" % v(tested))
        return 0
    newest = v(newer[0][0])
    marker = "Bambu Studio %s " % newest
    repo = os.environ.get("GITHUB_REPOSITORY")
    if os.environ.get("GITHUB_TOKEN") and repo:
        if any(t.startswith(marker) for t in issue_titles(repo)):
            print("an issue for Bambu Studio %s already exists" % newest)
            return 0
    elif not args.dry_run:
        sys.exit("GITHUB_TOKEN and GITHUB_REPOSITORY must be set to open an issue")

    rep = subprocess.run([sys.executable, SCRIPT, "update-catalog"], capture_output=True, text=True)
    report = (rep.stdout + rep.stderr).strip()
    if len(report) > MAX_REPORT:
        report = report[:MAX_REPORT] + "\n... (truncated; run update-catalog locally for the rest)"
    meaning = {0: "the setting catalog may have changed, but no format rule did",
               3: "**format rules changed: review each was/now pair against `bambu3mf.py`**"}
    title = "%sis newer than the tested %s" % (marker, v(tested))
    body = "\n".join([
        "Bambu Studio has %d release(s) newer than the newest version bambu3mf is tested on (%s):" % (len(newer), v(tested)),
        "",
        *["- [%s](https://github.com/%s/releases/tag/v%s) (%s%s)" % (v(r[0]), bambu3mf.BAMBU_REPO, v(r[0]), r[1],
                                                                   ", beta" if r[2] else "") for r in newer],
        "",
        "`update-catalog` (report only, against `%s` master) exited with %d: %s." % (
            bambu3mf.BAMBU_REPO, rep.returncode, meaning.get(rep.returncode, "it failed, see the report")),
        "",
        "<details><summary>update-catalog report</summary>",
        "",
        "```text",
        report,
        "```",
        "",
        "</details>",
        "",
        "Steps (SKILL.md, *Keeping up with Bambu Studio*), on a machine with a MakerWorld login:",
        "",
        "- [ ] `python3 scripts/bambu3mf.py fetch-corpus ~/bambu-3mf-corpus`: projects saved by the new version "
        "(set `MAKERWORLD_TOKEN` or pass `--firefox`; keep the files local, never commit them)",
        "- [ ] `python3 scripts/bambu3mf.py selftest ~/bambu-3mf-corpus/*.3mf`, fix every FAIL",
        "- [ ] review any format-rule changes above and update `bambu3mf.py` where Bambu's behaviour changed",
        "- [ ] `python3 scripts/bambu3mf.py update-catalog --write` (add `--accept-format` only after that review)",
        "- [ ] `python3 scripts/bambu3mf.py selftest NEW_FILES... --record`, then commit `scripts/*.json`",
        "- [ ] open a `build` output in the new Bambu Studio and slice it",
    ])
    if args.dry_run:
        print(title)
        print()
        print(body)
        return 0
    issue = github("repos/%s/issues" % repo, {"title": title, "body": body})
    print("opened %s" % issue["html_url"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
