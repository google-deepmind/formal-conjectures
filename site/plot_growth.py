import re
import subprocess
from datetime import datetime

conf = {
    'line_color': '#4285F4',
    'line_width': 2,
    'title': dict(
        text='Number of Lean files in Formal Conjectures',
        font=dict(size=18),
        x=0.5,
        xanchor='center'
    ),
    'width_pct': '90%',
    'height_px': 675,
    'max_width' : 1200, # 16:9 aspect ratio at max
    'start_date': '2025-05-28',
    'xlabel': 'Date',
    'ylabel': 'File Count',
    'out_path_prefix': 'site/data/file_counts'
}

# Only care about lean files in `FormalConjectures` subdir
LEAN_FILE = re.compile(r'^FormalConjectures/(?!ForMathlib/).*\.lean')

def count_lean_files(start_date):
    """
    Counts the Lean files at each commit, newest first

    Args:
        start_date (str): Date from which to start collecting commits

    Returns:
        list[list]: A `[datetime, count]` pair for each commit after `start_date`
    """
    # Each commit is a `sha,timestamp,parents` line followed by its changes against its first
    # parent, one `status<TAB>path` line per file. A root commit lists all of its files.
    command = ['git', 'log', '--root', '--diff-merges=first-parent', '--no-renames',
               '--name-status', '--pretty=format:%H,%ct,%P']
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", check=True)

    commits = []
    first_parents = {}
    changes = {}
    sha = None
    for line in result.stdout.split('\n'):
        if '\t' in line:
            status, path = line.split('\t', 1)
            if LEAN_FILE.match(path):
                changes[sha] += {'A': 1, 'D': -1}.get(status, 0)
        elif line:
            sha, timestamp, parents = line.split(',')
            commits.append((sha, int(timestamp)))
            first_parents[sha] = parents.split(' ')[0]
            changes[sha] = 0

    # `git log` can list a parent before its child when commit dates are skewed, so walk back
    # to the nearest counted ancestor instead of relying on the order. A root's parent is ''.
    counts = {'': 0}
    for sha, _ in commits:
        uncounted = []
        while sha not in counts:
            uncounted.append(sha)
            sha = first_parents[sha]
        for child in reversed(uncounted):
            counts[child] = counts[first_parents[child]] + changes[child]

    cutoff = datetime.fromisoformat(start_date).timestamp()
    return [[datetime.fromtimestamp(timestamp), counts[sha]]
            for sha, timestamp in commits if timestamp > cutoff]

def get_file_counts_over_time(start_date, columns):
    """
    Retrieves file counts over time

    Args:
        start_date (str): Date from which to start collecting commits
        columns (list[str]): Column labels for the returned df, should of length 2

    Returns:
        pd.DataFrame: A DataFrame with dates as the first column and file counts as the second
    """
    if not isinstance(columns, list) or len(columns) != 2:
      raise ValueError("The `columns` parameter should be a list of length 2.")

    # Imported here rather than at the top so the module can be imported without pandas,
    # which the tests do and the script-test CI job does not install.
    import pandas as pd

    return pd.DataFrame(count_lean_files(start_date), columns=columns)

def plot_file_counts(
      df,
      xlabel,
      ylabel,
      max_width,
      width_pct,
      height,
      line_color,
      line_width,
      title,
      out_path,
      theme):
    """
    Plots the number of files over time.

    Args:
        df (pd.DataFrame): A pandas DataFrame which should contain `xlabel` and `ylabel` as columns
        xlabel (str): The column from `df` to use as the `x`-axis
        ylabel (str): The column from `df` to use as the `y`-axis
        max_width (int): Maximum width of plot in `px`
        width_pct (str): % width of plot inside parent div
        height (int): Height of plot in `px`
        line_color (str): Colour of plotted graph
        line_width (float): Width of plotted line in `px`
        title (dict): Dictionary specifying graph title and style
        out_path (str): Save location of html
        theme (str): plotly template suffix to use as plot theme. E.g., use "dark" for "plotly_dark"
    """
    # Imported here for the same reason as pandas above.
    import plotly.express as px

    out_path = f"{out_path}_{theme}.html"
    fig = px.line(df, xlabel, ylabel)

    fig.update_layout(
        title=title,
        template=f"plotly_{theme}",
        hovermode='x unified',
        margin=dict(l=40, r=40, t=60, b=40),
        autosize=True
    )

    fig.update_yaxes(rangemode='tozero')

    fig.update_traces(
        line=dict(color=line_color, width=line_width, shape='hv'),
        marker=dict(size=6)
    )

    fig_html = fig.to_html(
        full_html=False,
        include_plotlyjs='cdn',
        config={'responsive': True}
    )

    styled_html = f"""
        <style>
            .plot-container {{
                width: {width_pct};
                max-width: {max_width}px;
                height: {height}px;
                margin: 0 auto;
                padding: 10px;
            }}
        </style>

        <div class="plot-container">
            {fig_html}
        </div>
    """

    with open(out_path, "w", encoding="utf-8") as f:
       f.write(styled_html)

if __name__ == "__main__":
    github_url = "https://github.com/google-deepmind/formal-conjectures"
    print(f"Generating growth plots for: {github_url}")

    columns = [conf['xlabel'], conf['ylabel']]
    df = get_file_counts_over_time(conf['start_date'], columns)
    for theme in ["white", "dark"]:
        plot_file_counts(
          df=df,
          xlabel=conf['xlabel'],
          ylabel=conf['ylabel'],
          max_width=conf['max_width'],
          width_pct=conf['width_pct'],
          height=conf['height_px'],
          line_color=conf['line_color'],
          line_width=conf['line_width'],
          title=conf['title'],
          out_path=conf['out_path_prefix'],
          theme=theme
        )
